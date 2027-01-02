/-
Copyright (c) 2027 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.TreeReconstruction.Graft
public import CslibFrontier.Algorithms.Lean.TreeReconstruction.RemovablePair
import Mathlib.Tactic.Linarith

/-!
# Reconstructing a tree from a rational distance table

The constructive direction of [MaclaganSturmfels2014], Lemma 4.3.6, p. 173:
“We prove the ‘if’ direction by induction on the number m of leaves.”
Here the labels form a nonempty list without duplicates and the distances may
vanish between distinct labels. We shorten the retained limb *before* recursing,
so grafting needs no search for an attachment point. This variant returns a rooted
binary realization with possibly zero lengths. It claims neither uniqueness nor
recognition of invalid inputs.
-/

public section

namespace Cslib.Algorithms.Lean.TreeReconstruction

open WeightedTree

variable {α : Type*} [DecidableEq α] {s : List α} {d : α → α → ℚ}

private def shorten (d : α → α → ℚ) (j : α) (y : ℚ≥0) (a b : α) : ℚ :=
  d a b - crossing y [j] a b

private theorem shorten_diag (j : α) (y : ℚ≥0) (a : α) (ha : d a a = 0) :
    shorten d j y a a = 0 := by simp [shorten, crossing, ha]

-- For unequal endpoints the cut subtracts one potential per endpoint.
-- On a diagonal this sum is still an upper bound for the subtraction.
private def potential (j : α) (y : ℚ≥0) (a : α) : ℚ := if a = j then y else 0

private theorem cut_eq (j : α) (y : ℚ≥0) {a b : α} (h : a ≠ b) :
    crossing y [j] a b = potential j y a + potential j y b := by
  by_cases ha : a = j
  · subst a
    simp [crossing, potential, Ne.symm h]
  · by_cases hb : b = j <;> simp [crossing, potential, ha, hb]

private theorem cut_le (j : α) (y : ℚ≥0) (a b : α) :
    crossing y [j] a b ≤ potential j y a + potential j y b := by
  by_cases h : a = b
  · subst b
    simp only [crossing, ↓reduceIte, potential]
    split <;> simp
  · exact (cut_eq j y h).le

private theorem shorten_fourPoint (hd : FourPoint d s) (hz : ∀ a ∈ s, d a a = 0)
    (hn : s.Nodup) {i j : α} (hj : j ∈ s) (y : ℚ≥0)
    (bound : ∀ a ∈ s, a ≠ i → a ≠ j → ∀ b ∈ s, b ≠ i → b ≠ j →
      d a b ≤ (d j a - y) + (d j b - y)) :
    FourPoint (shorten d j y) (s.erase i) := by
  have sym : ∀ a ∈ s.erase i, ∀ b ∈ s.erase i, shorten d j y a b = shorten d j y b a := by
    intro a ha b hb
    rw [shorten, shorten, hd.symm a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)]
    simp [crossing, eq_comm]
  have tri : ∀ a ∈ s.erase i, ∀ b ∈ s.erase i, ∀ c ∈ s.erase i,
      shorten d j y a c ≤ shorten d j y a b + shorten d j y b c := by
    intro a ha b hb c hc
    by_cases hab : a = b
    · subst b
      rw [shorten_diag j y a (hz a (List.mem_of_mem_erase ha)), zero_add]
    by_cases hbc : b = c
    · subst c
      rw [shorten_diag j y b (hz b (List.mem_of_mem_erase hb)), add_zero]
    obtain ⟨ai, as'⟩ := hn.mem_erase_iff.mp ha
    obtain ⟨ci, cs⟩ := hn.mem_erase_iff.mp hc
    by_cases h : b = j
    · subst b
      rw [shorten, shorten, shorten, hd.symm a as' j hj]
      simpa [crossing, hab, Ne.symm hbc] using bound a as' ai hab c cs ci (Ne.symm hbc)
    by_cases both : a = j ∧ c = j
    · obtain ⟨aj, cj⟩ := both
      subst a c
      obtain ⟨bi, bs⟩ := hn.mem_erase_iff.mp hb
      rw [shorten_diag _ _ _ (hz _ hj), sym b hb j ha]
      have bb := bound b bs bi h b bs bi h
      rw [hz b bs] at bb
      simpa [shorten, crossing, h] using bb
    have ac : crossing y [j] a c = potential j y a + potential j y c := by
      by_cases eq : a = c
      · subst c
        have aj : a ≠ j := fun e => both ⟨e, e⟩
        simp [crossing, potential, aj]
      exact cut_eq _ _ eq
    rw [shorten, shorten, shorten, cut_eq j y hab, cut_eq j y hbc,
      show potential j y b = 0 by simp [potential, h]]
    linarith only [ac, hd.triangle a as' b (List.mem_of_mem_erase hb) c cs]
  refine ⟨sym, tri, ?_⟩
  intro a ha b hb c hc e he
  by_cases hab : a = b
  · subst b
    rw [shorten_diag j y a (hz a (List.mem_of_mem_erase ha)), zero_add, sym a ha c hc]
    exact le_max_of_le_left (tri c hc a ha e he)
  by_cases hce : c = e
  · subst e
    rw [shorten_diag j y c (hz c (List.mem_of_mem_erase hc)), add_zero, sym b hb c hc]
    exact le_max_of_le_left (tri a ha c hc b hb)
  have h := hd.quartet a (List.mem_of_mem_erase ha) b (List.mem_of_mem_erase hb)
    c (List.mem_of_mem_erase hc) e (List.mem_of_mem_erase he)
  unfold shorten
  rw [cut_eq j y hab, cut_eq j y hce, le_max_iff]
  rcases le_max_iff.mp h with h | h
  · left
    linarith only [h, cut_le j y a c, cut_le j y b e]
  · right
    linarith only [h, cut_le j y a e, cut_le j y b c]

private theorem restore (hd : FourPoint d s) (hz : ∀ a ∈ s, d a a = 0)
    {i j : α} (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) {x y : ℚ≥0}
    (sum : (x : ℚ) + y = d i j)
    (row : ∀ l ∈ s, l ≠ i → l ≠ j → d i l = d j l - y + x)
    (a : α) (ha : a ∈ s) (b : α) (hb : b ∈ s) :
    shorten d j y (if a = i then j else a) (if b = i then j else b) +
      crossing x [i] a b + crossing y [j] a b = d a b := by
  by_cases ai : a = i
  · subst a
    by_cases bi : b = i
    · subst b
      simp [shorten, crossing, hz i hi, hz j hj]
    by_cases bj : b = j
    · subst b
      simp [shorten, crossing, hz j hj, hne, hne.symm, sum]
    simp [shorten, crossing, bi, bj, hne, row b hb bi bj]
  by_cases bi : b = i
  · subst b
    rw [hd.symm a ha i hi]
    by_cases aj : a = j
    · subst a
      simp [shorten, crossing, hz j hj, hne, hne.symm, sum]
    simp [shorten, crossing, ai, aj, hne, row a ha ai aj, hd.symm a ha j hj]
  simp [shorten, crossing, ai, bi]

private def build : ℕ → (α → α → ℚ) → List α → Option (WeightedTree α)
  | 0, _, _ | _, _, [] => none
  | _ + 1, _, [a] => some (leaf a)
  | _ + 1, d, [a, b] => some (fork 0 (leaf a) (d a b).toNNRat (leaf b))
  | n + 1, d, s@(_ :: _ :: _ :: _) => do
    let t ← findTriple d s
    let x := (limb d t.i t.j t.k).toNNRat
    let y := (limb d t.j t.i t.k).toNNRat
    let tree ← build n (shorten d t.j y) (s.erase t.i)
    return tree.graft t.i t.j x y

/-- Construct a weighted tree, using one recursive step per removed label.
The empty list gives `none`. Inputs outside `reconstruct_spec` are unchecked. -/
def reconstruct (d : α → α → ℚ) (s : List α) : Option (WeightedTree α) :=
  build s.length d s

private theorem build_spec (n : ℕ) (len : s.length ≤ n) (hs : s ≠ []) (hn : s.Nodup)
    (hd : FourPoint d s) (hz : ∀ a ∈ s, d a a = 0) :
    ∃ tree, build n d s = some tree ∧ tree.leaves.Perm s ∧
      ∀ a ∈ s, ∀ b ∈ s, tree.pathLength a b = d a b := by
  induction n generalizing s d with
  | zero => simp_all
  | succ n ih =>
    match s with
    | [] => contradiction
    | [a] =>
      refine ⟨leaf a, rfl, ?_, ?_⟩ <;> simp [leaves, pathLength, hz a (by simp)]
    | [a, b] =>
      have ha : a ∈ [a, b] := by simp
      have hb : b ∈ [a, b] := by simp
      have ab : a ≠ b := by simpa using hn
      have h := hd.symm a ha b hb
      have pos : 0 ≤ d a b := by linarith only [hz a ha, h, hd.triangle a ha b hb a ha]
      refine ⟨fork 0 (leaf a) (d a b).toNNRat (leaf b), rfl, ?_, ?_⟩
      · simp [leaves]
      simp [pathLength, leaves, crossing, ab, Rat.coe_toNNRat _ pos,
        hz a ha, hz b hb, ← h]
    | a :: b :: c :: l =>
      let s := a :: b :: c :: l
      obtain ⟨t, ht⟩ : ∃ t, findTriple d s = some t := by
        cases h : findTriple d s with
        | some t => exact ⟨t, rfl⟩
        | none =>
          exfalso
          apply findTriple_eq_none.mp h
          refine ⟨⟨a, b, c⟩, ?_⟩
          simp only [List.nodup_cons, List.mem_cons, not_or] at hn
          simp [Triple.Valid, s, hn]
      obtain ⟨valid, best⟩ := findTriple_spec ht
      obtain ⟨hx, hy, sum, row, bound⟩ := removablePair hd valid best
      obtain ⟨hi, hj, _, ne, _⟩ := valid
      let x := (limb d t.i t.j t.k).toNNRat
      let y := (limb d t.j t.i t.k).toNNRat
      have ex : (x : ℚ) = _ := Rat.coe_toNNRat _ hx
      have ey : (y : ℚ) = _ := Rat.coe_toNNRat _ hy
      have mem : t.j ∈ s.erase t.i := hn.mem_erase_iff.mpr ⟨ne.symm, hj⟩
      have red := shorten_fourPoint hd hz hn (i := t.i) hj y (by rw [ey]; exact bound)
      obtain ⟨u, hu, perm, dist⟩ := ih (s := s.erase t.i)
        (by rw [List.length_erase_of_mem hi]; dsimp [s]; simp at len; omega)
        (List.ne_nil_of_mem mem)
        (hn.erase _) red (fun z h => shorten_diag _ _ _ (hz z (List.mem_of_mem_erase h)))
      obtain ⟨p, spec⟩ := u.graft_spec (i := t.i) (j := t.j) x y
        (perm.nodup_iff.mpr (hn.erase _))
        (fun h => (hn.mem_erase_iff.mp (perm.mem_iff.mp h)).1 rfl) (perm.mem_iff.mpr mem)
      refine ⟨_, ?_, p.trans ((perm.cons _).trans (List.perm_cons_erase hi).symm), ?_⟩
      · rw [build]
        simp only [s] at ht hu
        simp [ht, hu, x, y]
      intro z hz' w hw
      have proj : ∀ v ∈ s, (if v = t.i then t.j else v) ∈ s.erase t.i := by
        intro v hv
        split
        · exact mem
        · exact hn.mem_erase_iff.mpr ⟨by assumption, hv⟩
      rw [spec, dist _ (proj z hz') _ (proj w hw)]
      exact restore hd hz hi hj ne (by rw [ex, ey]; exact sum) (by rw [ex, ey]; exact row)
        z hz' w hw

/-- Constructive sufficiency in Lemma 4.3.6 for nonempty rational tables, allowing
distinct labels at distance zero. The output has exactly the supplied labels and
realizes every ordered pair, including the diagonal. -/
theorem reconstruct_spec (hs : s ≠ []) (hn : s.Nodup) (hd : FourPoint d s)
    (hz : ∀ a ∈ s, d a a = 0) :
    ∃ tree, reconstruct d s = some tree ∧ tree.leaves.Perm s ∧
      ∀ a ∈ s, ∀ b ∈ s, tree.pathLength a b = d a b :=
  build_spec s.length le_rfl hs hn hd hz

-- Distinct labels may coincide even throughout a recursive subproblem.
example : ∃ tree, reconstruct (fun _ _ : ℕ => 0) [0, 1, 2] = some tree ∧
    tree.leaves.Perm [0, 1, 2] ∧
    ∀ a ∈ [0, 1, 2], ∀ b ∈ [0, 1, 2], tree.pathLength a b = 0 :=
  reconstruct_spec (by simp) (by decide)
    ⟨by intros; rfl, by intros; simp, by intros; simp⟩ (by intros; rfl)

end Cslib.Algorithms.Lean.TreeReconstruction
