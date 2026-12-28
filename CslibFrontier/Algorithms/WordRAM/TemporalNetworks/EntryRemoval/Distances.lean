/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Rows

/-!
# The first pass over the rows

The program copies the nonnegative and the negative entries into two tables and counts the negative
ones (`initP_loop`).
-/

public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.WordRAM.Signed (encodeDist)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}

/-! ### The matrix of nonnegative entries -/

/-- The first `k` time-points. -/
private def upto (n k : ℕ) : Finset (Fin n) := {z | z.val < k}

private theorem copyP_loop (h : Holds w ws σ s) (hf : Fits w (n + 1)) (x : Fin n)
    (hx : σ.done x = 1) :
    HT w s (forRangeProg copyP (⟨n, m, ws⟩, x) n) (6 * n) fun _ t =>
      Holds w ws { σ with
        P := Function.update σ.P x σ.rP
        T := Function.update σ.T x σ.rN
        done := Function.update σ.done x (1 + count σ.rN) } t := by
  refine loop (fun k t => Holds w ws { σ with
    P := fun i j => if i = x ∧ j.val < k then σ.rP j else σ.P i j
    T := fun i j => if i = x ∧ j.val < k then σ.rN j else σ.T i j
    done := Function.update σ.done x (1 + countOn (upto n k) σ.rN) } t)
    (h.cast (by simp [upto, countOn, ← hx])) (fun z t ht => ?_)
    fun t ht => ht.cast (by simp only [row_eq_update]; simp [upto])
  have hz : upto n (z + 1) = insert z (upto n z) := by
    ext y; simp only [upto, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  have hz' : z ∉ upto n z := by simp [upto]
  have hle : countOn (upto n z) σ.rN < n := (Finset.card_filter_le _ _).trans_lt <|
    (Finset.card_lt_univ_of_notMem hz').trans_eq (Fintype.card_fin n)
  unfold copyP
  refine rd (ht.lt_rP z) (ht.rP z) ?_
  refine cl (ht.wr_P x z (ht.rP z ▸ ht.fit _)) fun _ _ h₁ => ?_
  refine rd (h₁.lt_rN z) (h₁.rN z) ?_
  refine cl (h₁.wr_T x z (h₁.rN z ▸ h₁.fit _)) fun _ _ h₂ => ?_
  have e₁ := set2_row σ.P σ.rP x z
  have e₂ := set2_row σ.T σ.rN x z
  simp only [Signed.encodeDist_eq_one_iff]
  by_cases hN : σ.rN z = ⊤
  · simp only [hN, ite_true]
    refine .pure (h₂.cast ?_)
    rw [hN] at e₂
    simp only [e₁, hz, countOn_insert hz', hN, ite_true, Nat.add_zero]
    simp only [e₂]
  · simp only [hN, ite_false]
    refine rd (h₂.lt_done x) (h₂.done x) ?_
    refine (h₂.wr_done x ?_).mono (by omega) fun _ _ h₃ => h₃.cast ?_
    · simpa using hf.of_le (by omega)
    · simp only [e₁, e₂, hz, countOn_insert hz', hN, ite_false, Function.update_idem,
        Function.update_self, Nat.add_assoc]

/-- After the first pass `P` has the nonnegative entries, `T` has the negative ones, and the
counters are one more than their numbers. -/
theorem initP_loop (h : Holds w ws σ s) (hw : Room w M) (hf : Fits w (n + 1))
    (hN : NetBd σ.net M) :
    HT w s (forRangeProg initP ⟨n, m, ws⟩ n) ((13 * n + 21 * m + 2) * n) fun _ t =>
      ∃ rN rP, Holds w ws { σ with
        P := σ.net.nonnegPart
        T := σ.net.negPart
        done := fun x => 1 + count (σ.net.negPart x)
        rN := rN
        rP := rP } t := by
  refine loop (fun k t => ∃ rN rP, Holds w ws { σ with
    P := fun i => if i.val < k then σ.net.nonnegPart i else σ.P i
    T := fun i => if i.val < k then σ.net.negPart i else σ.T i
    done := fun i => if i.val < k then 1 + count (σ.net.negPart i) else σ.done i
    rN := rN
    rP := rP } t)
    ⟨σ.rN, σ.rP, by simpa using h⟩ (fun x t ⟨rN, rP, ht⟩ => ?_)
    fun t ⟨rN, rP, ht⟩ => ⟨rN, rP, by simpa using ht⟩
  unfold initP
  refine cl (ht.wr_done x (v := 1) (hf.of_le (by omega))) fun _ _ h₀ => ?_
  refine cl (rowProg_triple h₀ hw hN x) fun _ _ h₁ => ?_
  refine (copyP_loop h₁ hf x (by simp)).mono (by omega) fun _ _ h₂ =>
    ⟨σ.net.negPart x, σ.net.nonnegPart x, h₂.cast ?_⟩
  simp only [Function.update_idem, update_lt σ.net.nonnegPart, update_lt σ.net.negPart,
    update_lt fun i => 1 + count (σ.net.negPart i)]

end Cslib.Algorithms.WordRAM.EntryRemoval
