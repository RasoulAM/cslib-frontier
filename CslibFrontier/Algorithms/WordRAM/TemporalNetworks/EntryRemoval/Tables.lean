/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Steps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# The tables of the entry-removal program

Each round finishes a time-point whose negative entries lead to finished ones only. A dispatchable
network always has one, so after `n` rounds the tables are `ExtendedSTNU.worstDist` and
`ExtendedSTNU.waitDist` (`rounds_loop`).
-/

public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.WordRAM.Signed (encodeDist)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}

/-! ### The next time-point -/

private theorem findStep_loop (h : Holds w ws σ s) :
    HT w s (forRangeFoldProg findStep ⟨n, m, ws⟩ n n) (1 * n) fun r t =>
      ((r = n ∧ ∀ x, σ.done x ≠ 1) ∨ ∃ x : Fin n, r = x ∧ σ.done x = 1) ∧ Holds w ws σ t := by
  refine foldLoop (fun k r t => ((r = n ∧ ∀ x : Fin n, x.val < k → σ.done x ≠ 1) ∨
      ∃ x : Fin n, r = x ∧ σ.done x = 1) ∧ Holds w ws σ t)
    ⟨.inl ⟨rfl, by simp⟩, h⟩ (fun x r t ⟨hr, ht⟩ => ?_)
    fun r t ⟨hr, ht⟩ => ⟨hr.imp_left fun h => ⟨h.1, fun x => h.2 x x.isLt⟩, ht⟩
  unfold findStep
  refine rd (ht.lt_done x) (ht.done x) ?_
  by_cases hx : σ.done x = 1
  · rw [ite_eq_left hx]; exact .pure ⟨.inr ⟨x, rfl, hx⟩, ht⟩
  · rw [ite_eq_right hx]
    refine .pure ⟨hr.imp_left fun h => ⟨h.1, fun i hi => ?_⟩, ht⟩
    by_cases hix : i = x
    · rwa [hix]
    · exact h.2 i (by have : i.val ≠ x.val := fun h => hix (Fin.ext h)
                      omega)

private theorem uncount_loop (h : Holds w ws σ s) (x : Fin n) :
    HT w s (forRangeProg uncount (⟨n, m, ws⟩, x) n) (3 * n) fun _ t =>
      Holds w ws { σ with done := fun y => if σ.T y x = ⊤ then σ.done y else σ.done y - 1 } t := by
  set F : Fin n → ℕ := fun y => if σ.T y x = ⊤ then σ.done y else σ.done y - 1 with hF
  refine loop (fun k t => Holds w ws { σ with
    done := fun y => if y.val < k then F y else σ.done y } t) (by simpa using h)
    (fun y t ht => ?_) fun t ht => by simpa using ht
  have hd := ht.done y
  simp only [lt_irrefl, ite_false] at hd
  have hup := update_lt F σ.done y
  have hsame (he : F y = σ.done y) : Holds w ws { σ with
      done := fun z => if z.val < y.val + 1 then F z else σ.done z } t := by
    refine ht.cast ?_
    rw [← hup, he]
    congr 1
    exact (Function.update_eq_self_iff.mpr (by simp)).symm
  unfold uncount
  refine rd (ht.lt_done y) hd <| rd (ht.lt_T y x) (ht.T y x) ?_
  simp only [Signed.encodeDist_eq_one_iff]
  by_cases h₀ : σ.done y = 0
  · rw [ite_eq_left h₀]; exact .pure (hsame (by simp [hF, h₀]))
  rw [ite_eq_right h₀]
  by_cases h₁ : σ.T y x = ⊤
  · rw [ite_eq_left h₁]; exact .pure (hsame (by simp [hF, h₁]))
  · rw [ite_eq_right h₁]
    refine (ht.wr_done y ((hd ▸ ht.fit _ : Fits w (σ.done y)).of_le (Nat.sub_le _ 1))).mono
      (by omega) fun _ _ h₂ => h₂.cast ?_
    rw [← hup]
    simp only [hF, h₁, ite_false]

/-! ### All rounds -/

private theorem Rounds.mono {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {S : Finset (Fin n)}
    {T : Fin n → Fin n → WithTop ℤ} {Q : Fin n → Fin m → WithTop ℤ} {c : ℕ}
    (h : Rounds N S T Q b) (hbc : b ≤ c) : Rounds N S T Q c :=
  ⟨h.dist, h.wait, fun x y => (h.bdT x y).mono hbc, fun x k => (h.bdQ x k).mono hbc⟩

/-- What the finite entries from `x` add to the cost of its round. -/
@[expose] def weight (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (x : Fin n) : ℕ :=
  (4 * n + 4 * m) * count (N.negPart x) + (5 * n + 2) * count (N.wait x)

/-- After `r` rounds at least `r` time-points are finished. The groups are those of `σ₀`. The rows
of the others in `T` have their negative entries, and their counters are right. The budget `β` is
enough for the entries of these others. -/
private def Tables (N : ExtendedSTNU (Fin n) (Fin m) ℤ) (σ₀ : St n m) (M r β : ℕ) (σ : St n m) :
    Prop :=
  σ.net = N ∧ σ.root = σ₀.root ∧ σ.off = σ₀.off ∧ σ.P = N.nonnegDist (List.finRange n) ∧
    ∃ S : Finset (Fin n), (∀ z ∈ S, σ.done z = 0) ∧
      (∀ z ∉ S, σ.done z = 1 + countOn Sᶜ (N.negPart z) ∧ σ.T z = N.negPart z) ∧
      Rounds N S σ.T σ.Q (n * M + r * M) ∧ r ≤ S.card ∧ β = ∑ x ∈ Sᶜ, weight N x

private theorem round_triple {N : ExtendedSTNU (Fin n) (Fin m) ℤ} {σ₀ : St n m} {r β : ℕ}
    (h : Holds w ws σ s) (hf : Fits w (Lay.out ⟨n, m, ws⟩))
    (hw : Room w (2 * (n * M) + M)) (hbd : NetBd N M) (hD : N.IsDispatchable) (hN : N.WellFormed)
    (hσ : Tables N σ₀ M r β σ) (hr : r < n) (i : ℕ) :
    ∃ c, HT w s (round (⟨n, m, ws⟩, i)) c fun _ t => ∃ β', c + β' ≤ β + (15 * n + 27 * m + 5) ∧
      ∃ σ', Tables N σ₀ M (r + 1) β' σ' ∧ Holds w ws σ' t := by
  obtain ⟨rfl, hr₁, hr₂, hP, S, hS, hS', hR, hcard, rfl⟩ := hσ
  have hrM : (r + 1) * M ≤ n * M := Nat.mul_le_mul_right M hr
  have hrM' : (r + 1) * M = r * M + M := by ring
  have hwM : Room w M := hw.mono (by omega)
  obtain ⟨x, t, -, -, hrun, -, hx, ht⟩ :=
    Memory.FramedTriple.exists_eq (findStep_loop h)
  rcases hx with ⟨hxn, hx⟩ | ⟨x, rfl, hx⟩
  · have huniv : S = Finset.univ := by
      by_contra hne
      obtain ⟨x, hxS, hxt⟩ := hD.exists_negPart_eq_top hN Sᶜ
        (Finset.ne_empty_iff_nonempty.mp fun h => hne (by simpa using h))
      refine hx x ((hS' x (by simpa using hxS)).1.trans ?_)
      rw [countOn, Finset.filter_eq_empty_iff.mpr fun z hz => not_not.mpr (hxt z hz)]
      rfl
    refine ⟨1 * n + 1, ?_⟩
    unfold round
    refine rd h.pos rfl ?_
    refine cl hrun fun _ _ ⟨h₁, h₂⟩ => ?_
    subst h₁ h₂
    simp only [hxn, ite_true]
    refine .pure ⟨_, by omega, σ,
      ⟨rfl, hr₁, hr₂, hP, S, hS, hS', hR.mono (by omega), ?_, rfl⟩, ht⟩
    rw [huniv, Finset.card_univ, Fintype.card_fin]; exact hr
  · have hxS : x ∉ S := fun h => by simp [hS x h] at hx
    have htop : ∀ z, z ∉ S → σ.net.negPart x z = ⊤ := fun z hz => by
      have h₀ : countOn Sᶜ (σ.net.negPart x) = 0 := by have := (hS' x hxS).1; omega
      exact not_not.mp (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h₀) (by simpa))
    have hsum : ∑ y ∈ Sᶜ, weight σ.net y =
        weight σ.net x + ∑ y ∈ (insert x S)ᶜ, weight σ.net y := by
      rw [← Finset.insert_compl_insert hxS, Finset.sum_insert (by simp)]
    refine ⟨15 * n + 27 * m + 5 + weight σ.net x, ?_⟩
    unfold round
    refine rd h.pos rfl ?_
    refine cl hrun fun _ _ ⟨h₁, h₂⟩ => ?_
    subst h₁ h₂
    have hxn : ¬ x.val = n := x.isLt.ne
    simp only [hxn, ite_false]
    refine cl (rowProg_triple ht hwM hbd x) fun _ _ h₁ => ?_
    have hrdy : Ready σ.net { σ with rN := σ.net.negPart x, rP := σ.net.nonnegPart x } x M
        (n * M + r * M) :=
      { net := rfl, P := hP, rN := rfl, self := htop x hxS
        act := fun k hk he => negPart_act_ne_top hN hk (he ▸ htop x hxS)
        bd := hbd, le := by omega }
    have hw' : Room w (M + (n * M + r * M)) := hw.mono (by omega)
    have hwt : weight σ.net x = 4 * n * count (σ.net.negPart x) +
      4 * m * count (σ.net.negPart x) + (5 * n + 2) * count (σ.net.wait x) := by
      unfold weight; ring
    refine cl (fillT_triple h₁ hw' hf hrdy hR.bdT) fun _ _ h₂ => ?_
    refine cl (fillQ_triple h₂ hw' hf { hrdy with } hR.bdQ) fun _ _ h₃ => ?_
    refine cl (h₃.wr_done x (v := 0) (Nat.two_pow_pos w)) fun _ _ h₄ => ?_
    refine (uncount_loop h₄ x).mono (by omega) fun _ _ h₅ => ⟨_, by rw [hsum]; omega,
      { σ with
        T := Function.update σ.T x (nextT σ.net σ.T x)
        Q := Function.update σ.Q x (nextQ σ.net σ.Q x)
        done := _, rN := _, rP := _ },
      ⟨rfl, hr₁, hr₂, hP, insert x S, fun z hz => ?_, fun z hz => ?_,
        (hR.next hD hN hbd (by omega) htop).mono (by omega), ?_, rfl⟩, h₅⟩
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · simp
      · have hzx : z ≠ x := fun e => hxS (e ▸ hz)
        simp [hzx, hS z hz]
    · have hzx : z ≠ x := fun e => hz (e ▸ Finset.mem_insert_self x S)
      obtain ⟨h₁, h₂⟩ := hS' z fun h => hz (Finset.mem_insert_of_mem h)
      refine ⟨?_, by simp [hzx, h₂]⟩
      rw [← Finset.insert_compl_insert hxS, countOn_insert (by simp)] at h₁
      simp only [ne_eq, hzx, not_false_eq_true, Function.update_of_ne, h₂, h₁]
      split_ifs <;> omega
    · rw [Finset.card_insert_of_notMem hxS]; omega

theorem rounds_loop {N : ExtendedSTNU (Fin n) (Fin m) ℤ} (h : Holds w ws σ s)
    (hf : Fits w (Lay.out ⟨n, m, ws⟩))
    (hw : Room w (2 * (n * M) + M)) (hbd : NetBd N M) (hD : N.IsDispatchable) (hN : N.WellFormed)
    (hnet : σ.net = N) (hP : σ.P = N.nonnegDist (List.finRange n)) (hT : σ.T = N.negPart)
    (hdone : ∀ x, σ.done x = 1 + count (N.negPart x)) (hQ : ∀ i k, Bd (n * M) (σ.Q i k)) :
    HT w s (forRangeProg round ⟨n, m, ws⟩ n) (∑ x, weight N x + (15 * n + 27 * m + 5) * n)
      fun _ t => ∃ σ', σ'.net = N ∧ σ'.root = σ.root ∧ σ'.off = σ.off ∧
          σ'.T = N.worstDist (List.finRange n) ∧
          σ'.Q = N.waitDist (List.finRange n) ∧ (∀ i j, Bd (2 * (n * M)) (σ'.T i j)) ∧
          (∀ i k, Bd (2 * (n * M)) (σ'.Q i k)) ∧ Holds w ws σ' t := by
  have hσ : Tables N σ M 0 (∑ x, weight N x) σ := ⟨hnet, rfl, rfl, hP, ∅, by simp,
    fun z _ => ⟨by simpa using hdone z, by rw [hT]⟩,
    ⟨by simp, by simp, fun x y => by
      rw [hT]
      exact (bd_negPart hbd).mono ((Nat.le_mul_of_pos_left M x.pos).trans (by omega)),
      by simpa using hQ⟩, by simp, by simp⟩
  refine (forRangeProg_framed_budget (bodySafe := fun _ _ _ => True)
    (fun r β t => ∃ σ', Tables N σ M r β σ' ∧ Holds w ws σ' t) ⟨σ, hσ, h⟩
    (fun r hr β t ⟨σ', hσ', ht⟩ _ => ⟨trivial, round_triple ht hf hw hbd hD hN hσ' hr r⟩) ?_).2
  rintro β t ⟨σ', ⟨hnet, hr₁, hr₂, -, S, -, -, hR, hcard, -⟩, ht⟩ -
  have huniv : S = Finset.univ :=
    Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) (by simpa using hcard))
  subst huniv
  exact ⟨σ', hnet, hr₁, hr₂, funext₂ fun x y => hR.dist x (Finset.mem_univ x) y,
    funext₂ fun x k => hR.wait x (Finset.mem_univ x) k, fun i j => (hR.bdT i j).mono (by omega),
    fun i k => (hR.bdQ i k).mono (by omega), ht⟩
end Cslib.Algorithms.WordRAM.EntryRemoval
