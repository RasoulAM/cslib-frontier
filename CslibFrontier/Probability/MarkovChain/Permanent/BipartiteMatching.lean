/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bipartite matchings, symmetric differences, and JSV weight inequalities

Combinatorial foundation for the Jerrum-Sinclair-Vigoda (JSV) Markov chain on `K_{n,n}`:
bipartite matchings and `JSVState n` with unique holes (`holeLeft`, `holeRight`); activities,
the exact permanent bridge `totalPerfectActivity_eq_permanent`, and ideal weights `idealWeight`;
symmetric-difference alternating-path and even-cycle decomposition (`sdComponent_of_source`,
`sdComponent_of_no_source`) with component-flip invariants; and JSV Lemma 6(i)--(ii) and
Corollary 7(i)--(iii).

The bibliography key [JerrumSinclairVigoda2004] refers to the journal article (*J. ACM*
51(4):671--697, 2004, DOI `10.1145/1008731.1008738`), whose paywalled journal PDF was not opened.
All sequential section, equation, lemma, corollary, and page locators in this file
(`Sections 3--4`, `Eq. (1)`, `Lemma 6(i)--(ii)`, `Corollary 7(i)--(iii)`, `pp. 6--14`) follow the
open-access full-proof preprint ECCC Technical Report `TR00-079` (dated 19 July 2000, published
21 September 2000, 22 pp., SHA-256
`da63ce7399ffd5e2ace4c068bee247f9d487f09c949f97b1afba83c61a2f6028`), whose sequential theorem,
lemma, and corollary numbering matches the STOC 2001 author copy `perm2.pdf` (SHA-256
`86c8b21170e89da3eccead880f5ea2fb44c9853b7b39660d9c4c9ebdd088e9a3`) one-to-one, as documented in
`manual/sources/jsv-permanent.md`.

## Main definitions

* `Cslib.Probability.MarkovChain.Permanent.IsBipartiteMatching`, `JSVState`, `perfectMatchings`,
  `nearPerfectMatchings`: bipartite matchings and JSV state space.
* `Cslib.Probability.MarkovChain.Permanent.activity`, `totalPerfectActivity`, `totalNearActivity`,
  `idealWeight`: activities and ideal hole weights.
* `Cslib.Probability.MarkovChain.Permanent.sdNext`, `sdGraph`, `sdOrbit`, `sdFlipEdges`,
  `sdCompEdges`: symmetric-difference decomposition and component flips.

## Main results

* `Cslib.Probability.MarkovChain.Permanent.totalPerfectActivity_eq_permanent`: exact permanent
  bridge `totalPerfectActivity lam = (Matrix.of lam).permanent`.
* `Cslib.Probability.MarkovChain.Permanent.sdComponent_of_source`, `sdComponent_of_no_source`,
  `isBipartiteMatching_symmDiff_flip`, `prod_symmDiff_flip`: alternating-path/even-cycle
  decomposition and flip invariants.
* `Cslib.Probability.MarkovChain.Permanent.mul_totalNearActivity_le_totalPerfectActivity`,
  `mul_totalNearActivity_mul_le_totalPerfectActivity_mul`, `le_idealWeight`,
  `mul_idealWeight_le_idealWeight_mul`, `mul_le_idealWeight_mul`: JSV Lemma 6 and Corollary 7.

## References

* [M. Jerrum, A. Sinclair, and E. Vigoda, *A Polynomial-Time Approximation Algorithm for the
  Permanent of a Matrix with Nonnegative Entries*][JerrumSinclairVigoda2004], *J. ACM*
  51(4):671--697, 2004 (DOI `10.1145/1008731.1008738`; paywalled journal PDF not opened).
  All sequential locators in this file follow the open-access full-proof preprint ECCC Technical
  Report `TR00-079` (dated 19 July 2000, published 21 September 2000, 22 pp.,
  https://eccc.weizmann.ac.il/report/2000/079/, SHA-256
  `da63ce7399ffd5e2ace4c068bee247f9d487f09c949f97b1afba83c61a2f6028`): Sections 3--4 (pp. 6--14),
  Eq. (1) (p. 8), Lemma 6(i)--(ii) (pp. 13--14), and Corollary 7(i)--(iii) (p. 14), as documented
  in `manual/sources/jsv-permanent.md`.
-/

public section

open scoped BigOperators symmDiff
open Finset

namespace Cslib.Probability.MarkovChain.Permanent

/-! ### Bipartite matchings on `K_{n,n}` -/

section MatchingBasics

variable {n : ℕ} {M M₁ M₂ : Finset (Fin n × Fin n)}

/-- `M : Finset (Fin n × Fin n)` is a bipartite matching on `K_{n,n}` when no two distinct edges
share a left endpoint or a right endpoint. -/
@[expose] def IsBipartiteMatching (M : Finset (Fin n × Fin n)) : Prop :=
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

instance instDecidablePredIsBipartiteMatching : DecidablePred (@IsBipartiteMatching n) := fun _ =>
  @instDecidableAnd _ _
    (@Finset.decidableDforallFinset _ _ _ fun _ _ => Finset.decidableDforallFinset)
    (@Finset.decidableDforallFinset _ _ _ fun _ _ => Finset.decidableDforallFinset)

/-- Left endpoints covered by a set of bipartite edges `M`. -/
@[expose] def leftVerts (M : Finset (Fin n × Fin n)) : Finset (Fin n) := M.image Prod.fst

/-- Right endpoints covered by a set of bipartite edges `M`. -/
@[expose] def rightVerts (M : Finset (Fin n × Fin n)) : Finset (Fin n) := M.image Prod.snd

@[simp, scoped grind =]
theorem mem_leftVerts {i : Fin n} : i ∈ leftVerts M ↔ ∃ j, (i, j) ∈ M := by
  simp only [leftVerts, mem_image, Prod.exists, exists_and_right, exists_eq_right]

@[simp, scoped grind =]
theorem mem_rightVerts {j : Fin n} : j ∈ rightVerts M ↔ ∃ i, (i, j) ∈ M := by
  simp only [rightVerts, mem_image, Prod.exists, exists_eq_right]

theorem IsBipartiteMatching.eq_right_of_mem (hM : IsBipartiteMatching M) {i j₁ j₂ : Fin n}
    (h₁ : (i, j₁) ∈ M) (h₂ : (i, j₂) ∈ M) : j₁ = j₂ :=
  congrArg Prod.snd (hM.1 (i, j₁) h₁ (i, j₂) h₂ rfl)

theorem IsBipartiteMatching.eq_left_of_mem (hM : IsBipartiteMatching M) {i₁ i₂ j : Fin n}
    (h₁ : (i₁, j) ∈ M) (h₂ : (i₂, j) ∈ M) : i₁ = i₂ :=
  congrArg Prod.fst (hM.2 (i₁, j) h₁ (i₂, j) h₂ rfl)

theorem IsBipartiteMatching.card_leftVerts (hM : IsBipartiteMatching M) :
    (leftVerts M).card = M.card :=
  Finset.card_image_of_injOn fun _ h₁ _ h₂ h => hM.1 _ h₁ _ h₂ h

theorem IsBipartiteMatching.card_rightVerts (hM : IsBipartiteMatching M) :
    (rightVerts M).card = M.card :=
  Finset.card_image_of_injOn fun _ h₁ _ h₂ h => hM.2 _ h₁ _ h₂ h

theorem IsBipartiteMatching.subset (hM : IsBipartiteMatching M₂) (hsub : M₁ ⊆ M₂) :
    IsBipartiteMatching M₁ :=
  ⟨fun _ h₁ _ h₂ h => hM.1 _ (hsub h₁) _ (hsub h₂) h,
   fun _ h₁ _ h₂ h => hM.2 _ (hsub h₁) _ (hsub h₂) h⟩

theorem IsBipartiteMatching.erase (hM : IsBipartiteMatching M) (e : Fin n × Fin n) :
    IsBipartiteMatching (M.erase e) := hM.subset (Finset.erase_subset e M)

theorem IsBipartiteMatching.insert (hM : IsBipartiteMatching M) {u v : Fin n}
    (hu : u ∉ leftVerts M) (hv : v ∉ rightVerts M) : IsBipartiteMatching (insert (u, v) M) := by
  refine ⟨fun e₁ h₁ e₂ h₂ heq => ?_, fun e₁ h₁ e₂ h₂ heq => ?_⟩
  · rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
    · rfl
    · exact absurd (Finset.mem_image.mpr ⟨e₂, h₂, heq.symm⟩) hu
    · exact absurd (Finset.mem_image.mpr ⟨e₁, h₁, heq⟩) hu
    · exact hM.1 _ h₁ _ h₂ heq
  · rcases mem_insert.mp h₁ with rfl | h₁ <;> rcases mem_insert.mp h₂ with rfl | h₂
    · rfl
    · exact absurd (Finset.mem_image.mpr ⟨e₂, h₂, heq.symm⟩) hv
    · exact absurd (Finset.mem_image.mpr ⟨e₁, h₁, heq⟩) hv
    · exact hM.2 _ h₁ _ h₂ heq

theorem IsBipartiteMatching.leftVerts_erase (hM : IsBipartiteMatching M) {e : Fin n × Fin n}
    (he : e ∈ M) : leftVerts (M.erase e) = (leftVerts M).erase e.1 := by
  ext i
  simp only [mem_leftVerts, mem_erase]
  exact ⟨fun ⟨j, hne, hm⟩ => ⟨fun h => hne (hM.1 (i, j) hm e he h), j, hm⟩,
    fun ⟨hne, j, hm⟩ => ⟨j, fun h => hne (congrArg Prod.fst h), hm⟩⟩

theorem IsBipartiteMatching.rightVerts_erase (hM : IsBipartiteMatching M) {e : Fin n × Fin n}
    (he : e ∈ M) : rightVerts (M.erase e) = (rightVerts M).erase e.2 := by
  ext j
  simp only [mem_rightVerts, mem_erase]
  exact ⟨fun ⟨i, hne, hm⟩ => ⟨fun h => hne (hM.2 (i, j) hm e he h), i, hm⟩,
    fun ⟨hne, i, hm⟩ => ⟨i, fun h => hne (congrArg Prod.snd h), hm⟩⟩

theorem leftVerts_insert (M : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    leftVerts (insert e M) = insert e.1 (leftVerts M) := Finset.image_insert Prod.fst e M

theorem rightVerts_insert (M : Finset (Fin n × Fin n)) (e : Fin n × Fin n) :
    rightVerts (insert e M) = insert e.2 (rightVerts M) := Finset.image_insert Prod.snd e M

/-- Computable lookup of the right partner of `i` in `M` (unique when `IsBipartiteMatching M`). -/
@[expose] def matchRight (M : Finset (Fin n × Fin n)) (i : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun j => decide ((i, j) ∈ M)

/-- Computable lookup of the left partner of `j` in `M` (unique when `IsBipartiteMatching M`). -/
@[expose] def matchLeft (M : Finset (Fin n × Fin n)) (j : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide ((i, j) ∈ M)

private theorem find?_finRange_eq_some_iff {p : Fin n → Prop} [DecidablePred p]
    (huniq : ∀ a b, p a → p b → a = b) (x : Fin n) :
    (List.finRange n).find? (fun y => decide (p y)) = some x ↔ p x := by
  refine ⟨fun h => of_decide_eq_true (List.find?_some (p := fun y => decide (p y)) h), fun h => ?_⟩
  cases hf : (List.finRange n).find? (fun y => decide (p y)) with
  | none => exact absurd (decide_eq_true h) ((List.find?_eq_none.mp hf) x (List.mem_finRange x))
  | some _ => exact congrArg some (huniq _ _
      (of_decide_eq_true (List.find?_some (p := fun y => decide (p y)) hf)) h)

theorem IsBipartiteMatching.matchRight_eq_some_iff (hM : IsBipartiteMatching M) {i j : Fin n} :
    matchRight M i = some j ↔ (i, j) ∈ M :=
  find?_finRange_eq_some_iff (fun _ _ h₁ h₂ => hM.eq_right_of_mem h₁ h₂) j

theorem matchRight_eq_none_iff {i : Fin n} : matchRight M i = none ↔ i ∉ leftVerts M := by
  simp only [matchRight, List.find?_eq_none, List.mem_finRange, true_implies, decide_eq_true_eq,
    mem_leftVerts, not_exists]

theorem IsBipartiteMatching.matchLeft_eq_some_iff (hM : IsBipartiteMatching M) {i j : Fin n} :
    matchLeft M j = some i ↔ (i, j) ∈ M :=
  find?_finRange_eq_some_iff (fun _ _ h₁ h₂ => hM.eq_left_of_mem h₁ h₂) i

theorem matchLeft_eq_none_iff {j : Fin n} : matchLeft M j = none ↔ j ∉ rightVerts M := by
  simp only [matchLeft, List.find?_eq_none, List.mem_finRange, true_implies, decide_eq_true_eq,
    mem_rightVerts, not_exists]

end MatchingBasics

/-! ### The JSV state space `JSVState n` -/

/-- A state of the Jerrum-Sinclair-Vigoda Markov chain on `K_{n,n}`: a bipartite matching on
`Fin n × Fin n` that is either perfect (`card = n`) or near-perfect (`card + 1 = n`) —
ECCC TR00-079 (dated 19 July 2000, published 21 September 2000), Section 3, p. 6 (full-proof
preprint of [JerrumSinclairVigoda2004]). -/
@[ext]
structure JSVState (n : ℕ) where
  /-- The finite set of matched edges `(i, j) ∈ Fin n × Fin n`. -/
  edges : Finset (Fin n × Fin n)
  /-- No two edges share a left or right endpoint. -/
  isMatching : IsBipartiteMatching edges
  /-- Either perfect (`edges.card = n`) or near-perfect (`edges.card + 1 = n`). -/
  card_eq : edges.card = n ∨ edges.card + 1 = n

namespace JSVState

variable {n : ℕ} {M M₁ M₂ : JSVState n}

instance instDecidableEq : DecidableEq (JSVState n) :=
  fun A B => decidable_of_iff (A.edges = B.edges) ⟨fun h => JSVState.ext h, congrArg edges⟩

instance instFintype : Fintype (JSVState n) :=
  Fintype.ofEquiv
    {M : Finset (Fin n × Fin n) // IsBipartiteMatching M ∧ (M.card = n ∨ M.card + 1 = n)}
    { toFun := fun ⟨M, hM, hc⟩ => ⟨M, hM, hc⟩
      invFun := fun M => ⟨M.edges, M.isMatching, M.card_eq⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A JSV state is perfect when it covers all `n` left and right vertices (`card = n`). -/
@[expose] def IsPerfect (M : JSVState n) : Prop := M.edges.card = n

/-- A JSV state is near-perfect when it has `n - 1` edges (`card + 1 = n`). -/
@[expose] def IsNearPerfect (M : JSVState n) : Prop := M.edges.card + 1 = n

/-- A JSV state has holes `(u, v)` when it is near-perfect and misses `u` and `v`. -/
@[expose] def HasHoles (M : JSVState n) (u v : Fin n) : Prop :=
  M.IsNearPerfect ∧ u ∉ leftVerts M.edges ∧ v ∉ rightVerts M.edges

instance instDecidablePredIsPerfect : DecidablePred (@IsPerfect n) := fun M =>
  inferInstanceAs (Decidable (M.edges.card = n))

instance instDecidablePredIsNearPerfect : DecidablePred (@IsNearPerfect n) := fun M =>
  inferInstanceAs (Decidable (M.edges.card + 1 = n))

instance instDecidableHasHoles (M : JSVState n) (u v : Fin n) : Decidable (M.HasHoles u v) :=
  inferInstanceAs (Decidable (M.IsNearPerfect ∧ u ∉ leftVerts M.edges ∧ v ∉ rightVerts M.edges))

theorem isPerfect_or_isNearPerfect (M : JSVState n) : M.IsPerfect ∨ M.IsNearPerfect := M.card_eq

theorem not_isNearPerfect_of_isPerfect (h : M.IsPerfect) : ¬M.IsNearPerfect := by
  unfold IsPerfect IsNearPerfect at *
  omega

theorem not_isPerfect_of_isNearPerfect (h : M.IsNearPerfect) : ¬M.IsPerfect :=
  fun hp => not_isNearPerfect_of_isPerfect hp h

theorem notMem_edges_of_hasHoles {u v : Fin n} (h : M.HasHoles u v) : (u, v) ∉ M.edges :=
  fun hm => h.2.1 (mem_leftVerts.mpr ⟨v, hm⟩)

theorem leftVerts_eq_univ_of_isPerfect (h : M.IsPerfect) : leftVerts M.edges = Finset.univ :=
  Finset.eq_univ_of_card _ (by rw [M.isMatching.card_leftVerts, h, Fintype.card_fin])

private theorem card_sdiff_verts {s : Finset (Fin n)} (hs : s.card + 1 = n) :
    (Finset.univ \ s).card = 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private theorem sdiff_nonempty_of_card {s : Finset (Fin n)} (hs : s.card + 1 = n) :
    (Finset.univ \ s).Nonempty :=
  Finset.card_pos.mp ((card_sdiff_verts hs).symm ▸ Nat.zero_lt_one)

/-- The unique uncovered left vertex of a near-perfect matching. -/
def holeLeft (M : JSVState n) (h : M.IsNearPerfect) : Fin n :=
  (Finset.univ \ leftVerts M.edges).min'
    (sdiff_nonempty_of_card ((congrArg (· + 1) M.isMatching.card_leftVerts).trans h))

/-- The unique uncovered right vertex of a near-perfect matching. -/
def holeRight (M : JSVState n) (h : M.IsNearPerfect) : Fin n :=
  (Finset.univ \ rightVerts M.edges).min'
    (sdiff_nonempty_of_card ((congrArg (· + 1) M.isMatching.card_rightVerts).trans h))

theorem holeLeft_notMem (M : JSVState n) (h : M.IsNearPerfect) :
    M.holeLeft h ∉ leftVerts M.edges := (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

theorem holeRight_notMem (M : JSVState n) (h : M.IsNearPerfect) :
    M.holeRight h ∉ rightVerts M.edges := (Finset.mem_sdiff.mp (Finset.min'_mem _ _)).2

theorem eq_holeLeft_of_notMem (h : M.IsNearPerfect) {u : Fin n} (hu : u ∉ leftVerts M.edges) :
    u = M.holeLeft h :=
  Finset.card_le_one.mp
    (card_sdiff_verts ((congrArg (· + 1) M.isMatching.card_leftVerts).trans h)).le
    u (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩) _ (Finset.min'_mem _ _)

theorem eq_holeRight_of_notMem (h : M.IsNearPerfect) {v : Fin n} (hv : v ∉ rightVerts M.edges) :
    v = M.holeRight h :=
  Finset.card_le_one.mp
    (card_sdiff_verts ((congrArg (· + 1) M.isMatching.card_rightVerts).trans h)).le
    v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩) _ (Finset.min'_mem _ _)

theorem hasHoles_holeLeft_holeRight (M : JSVState n) (h : M.IsNearPerfect) :
    M.HasHoles (M.holeLeft h) (M.holeRight h) := ⟨h, M.holeLeft_notMem h, M.holeRight_notMem h⟩

theorem holeLeft_eq_of_hasHoles {u v : Fin n} (h : M.HasHoles u v) : M.holeLeft h.1 = u :=
  (M.eq_holeLeft_of_notMem h.1 h.2.1).symm

theorem holeRight_eq_of_hasHoles {u v : Fin n} (h : M.HasHoles u v) : M.holeRight h.1 = v :=
  (M.eq_holeRight_of_notMem h.1 h.2.2).symm

theorem mem_leftVerts_iff_ne_of_hasHoles {u v : Fin n} (h : M.HasHoles u v) (i : Fin n) :
    i ∈ leftVerts M.edges ↔ i ≠ u :=
  ⟨fun hm heq => h.2.1 (heq ▸ hm), fun hne => by_contra fun hn =>
    hne (M.holeLeft_eq_of_hasHoles h ▸ M.eq_holeLeft_of_notMem h.1 hn)⟩

theorem mem_rightVerts_iff_ne_of_hasHoles {u v : Fin n} (h : M.HasHoles u v) (j : Fin n) :
    j ∈ rightVerts M.edges ↔ j ≠ v :=
  ⟨fun hm heq => h.2.2 (heq ▸ hm), fun hne => by_contra fun hn =>
    hne (M.holeRight_eq_of_hasHoles h ▸ M.eq_holeRight_of_notMem h.1 hn)⟩

theorem hasHoles_unique {u₁ v₁ u₂ v₂ : Fin n} (h₁ : M.HasHoles u₁ v₁) (h₂ : M.HasHoles u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ :=
  ⟨(M.holeLeft_eq_of_hasHoles h₁).symm.trans (M.holeLeft_eq_of_hasHoles h₂),
   (M.holeRight_eq_of_hasHoles h₁).symm.trans (M.holeRight_eq_of_hasHoles h₂)⟩

/-- Construct the perfect matching corresponding to a permutation `σ : Equiv.Perm (Fin n)`. -/
def ofPerm (σ : Equiv.Perm (Fin n)) : JSVState n where
  edges := Finset.univ.image fun i : Fin n => (i, σ i)
  isMatching :=
    ⟨fun _ h₁ _ h₂ heq => by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h₂
        exact congrArg (fun i => (i, σ i)) heq,
     fun _ h₁ _ h₂ heq => by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h₂
        exact congrArg (fun i => (i, σ i)) (σ.injective heq)⟩
  card_eq := Or.inl <| by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fin]

@[simp, scoped grind =]
theorem edges_ofPerm (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).edges = Finset.univ.image fun i : Fin n => (i, σ i) := by rfl

@[scoped grind =]
theorem mem_edges_ofPerm (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (i, j) ∈ (ofPerm σ).edges ↔ σ i = j := by
  rw [edges_ofPerm]
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨_, ha, hb⟩ => ha ▸ hb, fun h => ⟨i, rfl, h⟩⟩

@[simp]
theorem isPerfect_ofPerm (σ : Equiv.Perm (Fin n)) : (ofPerm σ).IsPerfect := by
  rw [IsPerfect, edges_ofPerm, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    Finset.card_univ, Fintype.card_fin]

theorem ofPerm_injective : Function.Injective (@ofPerm n) := fun σ τ h =>
  Equiv.ext fun i =>
    ((mem_edges_ofPerm τ i (σ i)).mp (h ▸ (mem_edges_ofPerm σ i (σ i)).mpr rfl)).symm

/-- The canonical identity perfect matching `{(i, i) | i : Fin n}`. -/
@[expose] def idState (n : ℕ) : JSVState n := ofPerm 1

instance instNonempty : Nonempty (JSVState n) := ⟨idState n⟩

private theorem card_erase_add_one {M : JSVState n} (h : M.IsPerfect) {e : Fin n × Fin n}
    (he : e ∈ M.edges) : (M.edges.erase e).card + 1 = n := by
  rw [Finset.card_erase_of_mem he]
  have := Finset.card_pos.mpr ⟨e, he⟩
  unfold IsPerfect at h
  omega

/-- Remove an edge `e ∈ M.edges` from a perfect matching `M`. -/
def removeEdge (M : JSVState n) (h : M.IsPerfect) {e : Fin n × Fin n} (he : e ∈ M.edges) :
    JSVState n where
  edges := M.edges.erase e
  isMatching := M.isMatching.erase e
  card_eq := Or.inr (card_erase_add_one h he)

@[simp, scoped grind =]
theorem edges_removeEdge (M : JSVState n) (h : M.IsPerfect) {e : Fin n × Fin n}
    (he : e ∈ M.edges) : (M.removeEdge h he).edges = M.edges.erase e := by rfl

theorem hasHoles_removeEdge (M : JSVState n) (h : M.IsPerfect) {e : Fin n × Fin n}
    (he : e ∈ M.edges) : (M.removeEdge h he).HasHoles e.1 e.2 :=
  ⟨card_erase_add_one h he,
   (M.isMatching.leftVerts_erase he).symm ▸ Finset.notMem_erase _ _,
   (M.isMatching.rightVerts_erase he).symm ▸ Finset.notMem_erase _ _⟩

/-- Add the hole-closing edge `(u, v)` to a near-perfect matching with holes `(u, v)`. -/
def addEdge (M : JSVState n) {u v : Fin n} (h : M.HasHoles u v) : JSVState n where
  edges := insert (u, v) M.edges
  isMatching := M.isMatching.insert h.2.1 h.2.2
  card_eq := Or.inl <| by
    rw [Finset.card_insert_of_notMem (notMem_edges_of_hasHoles h)]
    exact h.1

@[simp, scoped grind =]
theorem edges_addEdge (M : JSVState n) {u v : Fin n} (h : M.HasHoles u v) :
    (M.addEdge h).edges = insert (u, v) M.edges := by rfl

theorem isPerfect_addEdge (M : JSVState n) {u v : Fin n} (h : M.HasHoles u v) :
    (M.addEdge h).IsPerfect := by
  rw [IsPerfect, edges_addEdge, Finset.card_insert_of_notMem (notMem_edges_of_hasHoles h)]
  exact h.1

theorem addEdge_inj {M₁ M₂ : JSVState n} {u v : Fin n} (h₁ : M₁.HasHoles u v)
    (h₂ : M₂.HasHoles u v) (heq : M₁.addEdge h₁ = M₂.addEdge h₂) : M₁ = M₂ := by
  have h := congrArg (fun M => M.edges.erase (u, v)) heq
  simp only [edges_addEdge, Finset.erase_insert (notMem_edges_of_hasHoles h₁),
    Finset.erase_insert (notMem_edges_of_hasHoles h₂)] at h
  exact JSVState.ext h

@[simp, scoped grind =]
theorem addEdge_removeEdge (M : JSVState n) (h : M.IsPerfect) {e : Fin n × Fin n}
    (he : e ∈ M.edges) : (M.removeEdge h he).addEdge (M.hasHoles_removeEdge h he) = M :=
  JSVState.ext (Finset.insert_erase he)

@[simp, scoped grind =]
theorem removeEdge_addEdge (M : JSVState n) {u v : Fin n} (h : M.HasHoles u v) :
    (M.addEdge h).removeEdge (M.isPerfect_addEdge h) (e := (u, v))
      ((edges_addEdge M h).symm ▸ Finset.mem_insert_self _ _) = M :=
  JSVState.ext (Finset.erase_insert (notMem_edges_of_hasHoles h))

end JSVState

/-! ### Partitions of `JSVState n` -/

section Partitions

variable {n : ℕ}

/-- The finset of perfect matchings in `JSVState n`. -/
def perfectMatchings (n : ℕ) : Finset (JSVState n) := Finset.univ.filter fun M => M.IsPerfect

/-- The finset of near-perfect matchings in `JSVState n` with holes `(u, v)`. -/
def nearPerfectMatchings (n : ℕ) (u v : Fin n) : Finset (JSVState n) :=
  Finset.univ.filter fun M => M.HasHoles u v

@[simp, scoped grind =]
theorem mem_perfectMatchings {M : JSVState n} : M ∈ perfectMatchings n ↔ M.IsPerfect := by
  simp only [perfectMatchings, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp, scoped grind =]
theorem mem_nearPerfectMatchings {M : JSVState n} {u v : Fin n} :
    M ∈ nearPerfectMatchings n u v ↔ M.HasHoles u v := by
  simp only [nearPerfectMatchings, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every perfect matching arises from a unique permutation `σ : Equiv.Perm (Fin n)`. -/
theorem exists_ofPerm_of_isPerfect {M : JSVState n} (h : M.IsPerfect) :
    ∃ σ : Equiv.Perm (Fin n), JSVState.ofPerm σ = M := by
  choose f hf using fun i : Fin n =>
    mem_leftVerts.mp (M.leftVerts_eq_univ_of_isPerfect h ▸ Finset.mem_univ i)
  have hinj : Function.Injective f := fun i₁ i₂ heq =>
    M.isMatching.eq_left_of_mem (hf i₁) (heq ▸ hf i₂)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), JSVState.ext ?_⟩
  ext ⟨i, j⟩
  rw [JSVState.mem_edges_ofPerm]
  exact ⟨fun hσ => hσ ▸ hf i, fun hm => M.isMatching.eq_right_of_mem (hf i) hm⟩

theorem card_perfectMatchings (n : ℕ) : (perfectMatchings n).card = n.factorial := by
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  refine (Finset.card_bij (fun σ _ => JSVState.ofPerm σ)
    (fun σ _ => mem_perfectMatchings.mpr (JSVState.isPerfect_ofPerm σ))
    (fun _ _ _ _ h => JSVState.ofPerm_injective h) fun M hM => ?_).symm
  obtain ⟨σ, hσ⟩ := exists_ofPerm_of_isPerfect (mem_perfectMatchings.mp hM)
  exact ⟨σ, Finset.mem_univ σ, hσ⟩

/-- Decomposition of a sum over `JSVState n` into perfect and near-perfect matchings. -/
theorem sum_jsvState {α : Type*} [AddCommMonoid α] (f : JSVState n → α) :
    ∑ M : JSVState n, f M =
      ∑ M ∈ perfectMatchings n, f M +
        ∑ u : Fin n, ∑ v : Fin n, ∑ M ∈ nearPerfectMatchings n u v, f M := by
  let nearAll := (Finset.univ : Finset (Fin n × Fin n)).biUnion
    fun p => nearPerfectMatchings n p.1 p.2
  have hpart : (Finset.univ : Finset (JSVState n)) = perfectMatchings n ∪ nearAll := by
    ext M
    simp only [nearAll, Finset.mem_univ, Finset.mem_union, mem_perfectMatchings,
      Finset.mem_biUnion, mem_nearPerfectMatchings, true_and, true_iff]
    exact M.isPerfect_or_isNearPerfect.imp id
      fun hn => ⟨(M.holeLeft hn, M.holeRight hn), M.hasHoles_holeLeft_holeRight hn⟩
  have hdisj : Disjoint (perfectMatchings n) nearAll := Finset.disjoint_left.mpr fun _ hM hU =>
    let ⟨_, _, hp⟩ := Finset.mem_biUnion.mp hU
    JSVState.not_isNearPerfect_of_isPerfect (mem_perfectMatchings.mp hM)
      (mem_nearPerfectMatchings.mp hp).1
  have hpair : ((Finset.univ : Finset (Fin n × Fin n)) : Set (Fin n × Fin n)).PairwiseDisjoint
      (fun p => nearPerfectMatchings n p.1 p.2) := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      let h := JSVState.hasHoles_unique (mem_nearPerfectMatchings.mp h₁)
        (mem_nearPerfectMatchings.mp h₂)
      hne (Prod.ext h.1 h.2)
  conv_lhs => rw [hpart]
  rw [Finset.sum_union hdisj, Finset.sum_biUnion hpair, Fintype.sum_prod_type]

end Partitions

/-! ### Activities, permanent bridge, and ideal weights -/

section Activities

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

/-- The activity `λ(M) = ∏_{e ∈ M} λ(e)` of a matching `M : JSVState n` — ECCC TR00-079 (dated
19 July 2000, published 21 September 2000), Section 3, p. 7 (full-proof preprint of
[JerrumSinclairVigoda2004]). -/
@[expose] def activity (lam : Fin n → Fin n → ℝ) (M : JSVState n) : ℝ :=
  ∏ e ∈ M.edges, lam e.1 e.2

theorem activity_nonneg (hlam : ∀ i j, 0 ≤ lam i j) (M : JSVState n) : 0 ≤ activity lam M :=
  Finset.prod_nonneg fun e _ => hlam e.1 e.2

theorem activity_pos (hlam : ∀ i j, 0 < lam i j) (M : JSVState n) : 0 < activity lam M :=
  Finset.prod_pos fun e _ => hlam e.1 e.2

@[simp, scoped grind =]
theorem activity_ofPerm (lam : Fin n → Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    activity lam (JSVState.ofPerm σ) = ∏ i : Fin n, lam i (σ i) := by
  rw [activity, JSVState.edges_ofPerm,
    Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]

@[simp, scoped grind =]
theorem activity_addEdge (lam : Fin n → Fin n → ℝ) (M : JSVState n) {u v : Fin n}
    (h : M.HasHoles u v) : activity lam (M.addEdge h) = lam u v * activity lam M := by
  rw [activity, JSVState.edges_addEdge, Finset.prod_insert (JSVState.notMem_edges_of_hasHoles h),
    activity]

theorem activity_le_pow {c : ℝ} (hnn : ∀ i j, 0 ≤ lam i j) (hle : ∀ i j, lam i j ≤ c)
    (M : JSVState n) : activity lam M ≤ c ^ M.edges.card := by
  rw [activity, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun e _ => hnn e.1 e.2) (fun e _ => hle e.1 e.2)

theorem pow_le_activity {c : ℝ} (hc : 0 ≤ c) (hle : ∀ i j, c ≤ lam i j) (M : JSVState n) :
    c ^ M.edges.card ≤ activity lam M := by
  rw [activity, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => hc) (fun e _ => hle e.1 e.2)

/-- Total activity `λ(ℳ)` of all perfect matchings on `K_{n,n}`. -/
@[expose] def totalPerfectActivity (lam : Fin n → Fin n → ℝ) : ℝ :=
  ∑ M ∈ perfectMatchings n, activity lam M

/-- Total activity `λ(ℳ(u, v))` of all near-perfect matchings with holes `(u, v)`. -/
@[expose] def totalNearActivity (lam : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  ∑ M ∈ nearPerfectMatchings n u v, activity lam M

/-- **Exact permanent bridge:** the total activity of all perfect matchings on `K_{n,n}` equals
the matrix permanent `(Matrix.of lam).permanent`. -/
theorem totalPerfectActivity_eq_permanent (lam : Fin n → Fin n → ℝ) :
    totalPerfectActivity lam = (Matrix.of lam).permanent := by
  rw [totalPerfectActivity, Matrix.permanent]
  symm
  refine Finset.sum_bij (fun σ _ => JSVState.ofPerm σ⁻¹)
    (fun σ _ => mem_perfectMatchings.mpr (JSVState.isPerfect_ofPerm σ⁻¹))
    (fun _ _ _ _ h => inv_injective (JSVState.ofPerm_injective h))
    (fun M hM => by
      obtain ⟨σ, hσ⟩ := exists_ofPerm_of_isPerfect (mem_perfectMatchings.mp hM)
      exact ⟨σ⁻¹, Finset.mem_univ σ⁻¹, by simpa only [inv_inv] using hσ⟩)
    (fun σ _ => by
      rw [activity_ofPerm]
      refine (Finset.prod_congr rfl fun _ _ => ?_).trans (Equiv.prod_comp σ fun i => lam i (σ⁻¹ i))
      simp only [Matrix.of_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply])

theorem totalPerfectActivity_nonneg (hlam : ∀ i j, 0 ≤ lam i j) : 0 ≤ totalPerfectActivity lam :=
  Finset.sum_nonneg fun M _ => activity_nonneg hlam M

theorem totalPerfectActivity_pos (hlam : ∀ i j, 0 < lam i j) : 0 < totalPerfectActivity lam :=
  Finset.sum_pos (fun M _ => activity_pos hlam M)
    ⟨JSVState.idState n, mem_perfectMatchings.mpr (JSVState.isPerfect_ofPerm 1)⟩

theorem totalPerfectActivity_le_factorial_mul_pow {c : ℝ} (hnn : ∀ i j, 0 ≤ lam i j)
    (hle : ∀ i j, lam i j ≤ c) : totalPerfectActivity lam ≤ (n.factorial : ℝ) * c ^ n :=
  (Finset.sum_le_sum fun M hM =>
    (activity_le_pow hnn hle M).trans_eq (congrArg (c ^ ·) (mem_perfectMatchings.mp hM))).trans_eq
    (by rw [Finset.sum_const, card_perfectMatchings, nsmul_eq_mul])

theorem totalNearActivity_nonneg (hlam : ∀ i j, 0 ≤ lam i j) (u v : Fin n) :
    0 ≤ totalNearActivity lam u v := Finset.sum_nonneg fun M _ => activity_nonneg hlam M

theorem totalNearActivity_pos (hlam : ∀ i j, 0 < lam i j) (u v : Fin n) :
    0 < totalNearActivity lam u v :=
  Finset.sum_pos (fun M _ => activity_pos hlam M)
    ⟨(JSVState.ofPerm (Equiv.swap u v)).removeEdge (JSVState.isPerfect_ofPerm _)
      ((JSVState.mem_edges_ofPerm _ u v).mpr (Equiv.swap_apply_left u v)),
     mem_nearPerfectMatchings.mpr (JSVState.hasHoles_removeEdge _ _ _)⟩

/-- The ideal hole weight `w*(u, v) = λ(ℳ) / λ(ℳ(u, v))` — ECCC TR00-079 (dated 19 July 2000,
published 21 September 2000), Section 3, Eq. (1), p. 8 (full-proof preprint of
[JerrumSinclairVigoda2004]). -/
@[expose] noncomputable def idealWeight (lam : Fin n → Fin n → ℝ) (u v : Fin n) : ℝ :=
  totalPerfectActivity lam / totalNearActivity lam u v

theorem idealWeight_nonneg (hlam : ∀ i j, 0 ≤ lam i j) (u v : Fin n) : 0 ≤ idealWeight lam u v :=
  div_nonneg (totalPerfectActivity_nonneg hlam) (totalNearActivity_nonneg hlam u v)

theorem idealWeight_pos (hlam : ∀ i j, 0 < lam i j) (u v : Fin n) : 0 < idealWeight lam u v :=
  div_pos (totalPerfectActivity_pos hlam) (totalNearActivity_pos hlam u v)

theorem idealWeight_mul_totalNearActivity (hlam : ∀ i j, 0 < lam i j) (u v : Fin n) :
    idealWeight lam u v * totalNearActivity lam u v = totalPerfectActivity lam :=
  div_mul_cancel₀ _ (totalNearActivity_pos hlam u v).ne'

/-- Perfect matchings containing a fixed edge `(u, v)` contribute `lam u v * λ(ℳ(u, v))`. -/
theorem sum_activity_perfectMatchings_mem_edge (lam : Fin n → Fin n → ℝ) (u v : Fin n) :
    ∑ M ∈ (perfectMatchings n).filter (fun M => (u, v) ∈ M.edges), activity lam M =
      lam u v * totalNearActivity lam u v := by
  rw [totalNearActivity, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun M hM => M.addEdge (mem_nearPerfectMatchings.mp hM))
    (fun M hM => Finset.mem_filter.mpr ⟨mem_perfectMatchings.mpr
      (M.isPerfect_addEdge (mem_nearPerfectMatchings.mp hM)), by simp⟩)
    (fun _ h₁ _ h₂ h =>
      JSVState.addEdge_inj (mem_nearPerfectMatchings.mp h₁) (mem_nearPerfectMatchings.mp h₂) h)
    (fun M hM => by
      rw [Finset.mem_filter, mem_perfectMatchings] at hM
      exact ⟨M.removeEdge hM.1 hM.2,
        mem_nearPerfectMatchings.mpr (M.hasHoles_removeEdge hM.1 hM.2),
        M.addEdge_removeEdge hM.1 hM.2⟩)
    (fun M hM => (activity_addEdge lam M (mem_nearPerfectMatchings.mp hM)).symm)

end Activities

/-! ### Bipartite symmetric-difference decomposition and component flips -/

section SymmDiffDecomposition

variable {n : ℕ} {M₁ M₂ : Finset (Fin n × Fin n)}

/-- Oriented partial bijection on `Fin n ⊕ Fin n` associated with two matchings `M₁, M₂`:
edges of `M₁ \ M₂` go from left to right and edges of `M₂ \ M₁` go from right to left. -/
def sdNext (M₁ M₂ : Finset (Fin n × Fin n)) : Fin n ⊕ Fin n → Option (Fin n ⊕ Fin n)
  | .inl i => (matchRight (M₁ \ M₂) i).map Sum.inr
  | .inr j => (matchLeft (M₂ \ M₁) j).map Sum.inl

@[simp, scoped grind =]
theorem sdNext_inl (M₁ M₂ : Finset (Fin n × Fin n)) (i : Fin n) :
    sdNext M₁ M₂ (.inl i) = (matchRight (M₁ \ M₂) i).map Sum.inr := by rfl

@[simp, scoped grind =]
theorem sdNext_inr (M₁ M₂ : Finset (Fin n × Fin n)) (j : Fin n) :
    sdNext M₁ M₂ (.inr j) = (matchLeft (M₂ \ M₁) j).map Sum.inl := by rfl

theorem sdNext_eq_some_iff_inl (h₁ : IsBipartiteMatching M₁) {i : Fin n} {y : Fin n ⊕ Fin n} :
    sdNext M₁ M₂ (.inl i) = some y ↔ ∃ j, y = .inr j ∧ (i, j) ∈ M₁ \ M₂ := by
  rw [sdNext_inl, Option.map_eq_some_iff]
  exact exists_congr fun _ => by
    rw [(h₁.subset Finset.sdiff_subset).matchRight_eq_some_iff, and_comm, eq_comm]

theorem sdNext_eq_some_iff_inr (h₂ : IsBipartiteMatching M₂) {j : Fin n} {y : Fin n ⊕ Fin n} :
    sdNext M₁ M₂ (.inr j) = some y ↔ ∃ i, y = .inl i ∧ (i, j) ∈ M₂ \ M₁ := by
  rw [sdNext_inr, Option.map_eq_some_iff]
  exact exists_congr fun _ => by
    rw [(h₂.subset Finset.sdiff_subset).matchLeft_eq_some_iff, and_comm, eq_comm]

theorem sdNext_eq_none_inl_of_notMem {i : Fin n} (hi : i ∉ leftVerts M₁) :
    sdNext M₁ M₂ (.inl i) = none := by
  rw [sdNext_inl, Option.map_eq_none_iff, matchRight_eq_none_iff]
  exact fun hm => hi (Finset.image_subset_image Finset.sdiff_subset hm)

theorem sdNext_eq_none_inr_of_notMem {j : Fin n} (hj : j ∉ rightVerts M₂) :
    sdNext M₁ M₂ (.inr j) = none := by
  rw [sdNext_inr, Option.map_eq_none_iff, matchLeft_eq_none_iff]
  exact fun hm => hj (Finset.image_subset_image Finset.sdiff_subset hm)

/-- `sdNext M₁ M₂` and `sdNext M₂ M₁` are exact partial inverses. -/
theorem sdNext_eq_some_iff_rev (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x y : Fin n ⊕ Fin n} : sdNext M₁ M₂ x = some y ↔ sdNext M₂ M₁ y = some x := by
  cases x <;> cases y
  · simp [sdNext_inl]
  · simp only [sdNext_eq_some_iff_inl h₁, sdNext_eq_some_iff_inr h₁, Sum.inr.injEq, Sum.inl.injEq,
      exists_eq_left']
  · simp only [sdNext_eq_some_iff_inr h₂, sdNext_eq_some_iff_inl h₂, Sum.inl.injEq, Sum.inr.injEq,
      exists_eq_left']
  · simp [sdNext_inr]

/-- The bipartite simple graph on `Fin n ⊕ Fin n` whose edges are `M₁ ∆ M₂`. -/
def sdGraph (M₁ M₂ : Finset (Fin n × Fin n)) : SimpleGraph (Fin n ⊕ Fin n) where
  Adj
    | .inl i, .inr j => (i, j) ∈ M₁ ∆ M₂
    | .inr j, .inl i => (i, j) ∈ M₁ ∆ M₂
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h => by cases x <;> exact h⟩

@[simp, scoped grind =]
theorem sdGraph_adj_inl_inr (M₁ M₂ : Finset (Fin n × Fin n)) (i j : Fin n) :
    (sdGraph M₁ M₂).Adj (.inl i) (.inr j) ↔ (i, j) ∈ M₁ ∆ M₂ := by rfl

@[simp, scoped grind =]
theorem sdGraph_adj_inr_inl (M₁ M₂ : Finset (Fin n × Fin n)) (j i : Fin n) :
    (sdGraph M₁ M₂).Adj (.inr j) (.inl i) ↔ (i, j) ∈ M₁ ∆ M₂ := by rfl

@[simp]
theorem sdGraph_adj_inl_inl (M₁ M₂ : Finset (Fin n × Fin n)) (i₁ i₂ : Fin n) :
    ¬(sdGraph M₁ M₂).Adj (.inl i₁) (.inl i₂) := by simp [sdGraph]

scoped grind_pattern sdGraph_adj_inl_inl => (sdGraph M₁ M₂).Adj (.inl i₁) (.inl i₂)

@[simp]
theorem sdGraph_adj_inr_inr (M₁ M₂ : Finset (Fin n × Fin n)) (j₁ j₂ : Fin n) :
    ¬(sdGraph M₁ M₂).Adj (.inr j₁) (.inr j₂) := by simp [sdGraph]

scoped grind_pattern sdGraph_adj_inr_inr => (sdGraph M₁ M₂).Adj (.inr j₁) (.inr j₂)

theorem sdGraph_eq_of_symmDiff_eq {M₁' M₂' : Finset (Fin n × Fin n)}
    (h : M₁ ∆ M₂ = M₁' ∆ M₂') : sdGraph M₁ M₂ = sdGraph M₁' M₂' := by
  ext x y
  cases x <;> cases y <;> simp [h]

theorem sdGraph_comm (M₁ M₂ : Finset (Fin n × Fin n)) : sdGraph M₁ M₂ = sdGraph M₂ M₁ :=
  sdGraph_eq_of_symmDiff_eq (symmDiff_comm M₁ M₂)

/-- Adjacency in `sdGraph M₁ M₂` coincides with directed arcs of `sdNext M₁ M₂` and
`sdNext M₂ M₁`. -/
theorem sdGraph_adj_iff_sdNext (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x y : Fin n ⊕ Fin n} :
    (sdGraph M₁ M₂).Adj x y ↔ sdNext M₁ M₂ x = some y ∨ sdNext M₂ M₁ x = some y := by
  cases x <;> cases y
  · simp [sdNext_inl]
  · simp only [sdGraph_adj_inl_inr, sdNext_eq_some_iff_inl h₁, sdNext_eq_some_iff_inl h₂,
      Sum.inr.injEq, exists_eq_left', Finset.mem_symmDiff, Finset.mem_sdiff]
  · simp only [sdGraph_adj_inr_inl, sdNext_eq_some_iff_inr h₂, sdNext_eq_some_iff_inr h₁,
      Sum.inl.injEq, exists_eq_left', Finset.mem_symmDiff, Finset.mem_sdiff, or_comm]
  · simp [sdNext_inr]

/-- Iterated partial orbit of a partial map `f : α → Option α` starting at `x`. -/
def sdOrbit {α : Type*} (f : α → Option α) (x : α) : ℕ → Option α
  | 0 => some x
  | k + 1 => (sdOrbit f x k).bind f

@[simp, scoped grind =]
theorem sdOrbit_zero {α : Type*} (f : α → Option α) (x : α) : sdOrbit f x 0 = some x := by rfl

@[simp, scoped grind =]
theorem sdOrbit_succ {α : Type*} (f : α → Option α) (x : α) (k : ℕ) :
    sdOrbit f x (k + 1) = (sdOrbit f x k).bind f := by rfl

/-- Any vertex reached along `sdOrbit (sdNext M₁ M₂)` is reachable in `sdGraph M₁ M₂`. -/
theorem sdOrbit_reachable (x : Fin n ⊕ Fin n) :
    ∀ k {w : Fin n ⊕ Fin n}, sdOrbit (sdNext M₁ M₂) x k = some w → (sdGraph M₁ M₂).Reachable x w
  | 0, _, hw => by
    cases hw
    exact SimpleGraph.Reachable.refl x
  | k + 1, _, hw => by
    obtain ⟨u, hu, huw⟩ := Option.bind_eq_some_iff.mp hw
    refine (sdOrbit_reachable x k hu).trans (SimpleGraph.Adj.reachable ?_)
    cases u with
    | inl i =>
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp huw
      exact Finset.mem_symmDiff.mpr (Or.inl (Finset.mem_sdiff.mp (of_decide_eq_true
        (List.find?_some (p := fun j => decide ((i, j) ∈ M₁ \ M₂)) hj))))
    | inr j =>
      obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp huw
      exact Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp (of_decide_eq_true
        (List.find?_some (p := fun i => decide ((i, j) ∈ M₂ \ M₁)) hi))))

private theorem mem_of_reachable_of_closed {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ a ∈ S, ∀ b, G.Adj a b → b ∈ S) {x w : V} (hx : x ∈ S)
    (hr : G.Reachable x w) : w ∈ S := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hx
  | cons hadj _ ih => exact ih (hclosed _ hx _ hadj)

/-- If two orbit steps hit the same vertex, shifting by their difference returns to `x`. -/
theorem sdOrbit_shift_eq (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x : Fin n ⊕ Fin n} :
    ∀ {i j : ℕ} {w : Fin n ⊕ Fin n}, i ≤ j →
      sdOrbit (sdNext M₁ M₂) x i = some w → sdOrbit (sdNext M₁ M₂) x j = some w →
      sdOrbit (sdNext M₁ M₂) x (j - i) = some x
  | 0, _, _, _, hi, hj => by
    cases hi
    simpa only [Nat.sub_zero] using hj
  | i + 1, j, _, hij, hi, hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    obtain ⟨u₁, hu₁, hs₁⟩ := Option.bind_eq_some_iff.mp hi
    obtain ⟨u₂, hu₂, hs₂⟩ := Option.bind_eq_some_iff.mp hj
    have hu := Option.some.inj
      (((sdNext_eq_some_iff_rev h₁ h₂).mp hs₁).symm.trans ((sdNext_eq_some_iff_rev h₁ h₂).mp hs₂))
    rw [Nat.succ_sub_succ_eq_sub]
    exact sdOrbit_shift_eq h₁ h₂ (by omega) hu₁ (hu ▸ hu₂)

/-- Parity invariant of bipartite alternating orbits: step `k` lies on the same side as `x` iff
`k` is even. -/
theorem sdOrbit_isLeft_iff (x : Fin n ⊕ Fin n) :
    ∀ k {w : Fin n ⊕ Fin n}, sdOrbit (sdNext M₁ M₂) x k = some w →
      (w.isLeft ↔ (x.isLeft ↔ Even k))
  | 0, _, hw => by
    cases hw
    simp
  | k + 1, w, hw => by
    obtain ⟨u, hu, huw⟩ := Option.bind_eq_some_iff.mp hw
    have ih := sdOrbit_isLeft_iff x k hu
    have hflip : w.isLeft = !u.isLeft := by
      cases u with
      | inl _ =>
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp huw
        rfl
      | inr _ =>
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp huw
        rfl
    rw [hflip, Nat.even_add_one]
    cases hlu : u.isLeft <;> cases hlx : x.isLeft <;> simp_all

private theorem sdOrbit_prev_of_succ (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x : Fin n ⊕ Fin n} {k : ℕ} {a b : Fin n ⊕ Fin n}
    (hk : sdOrbit (sdNext M₁ M₂) x (k + 1) = some a) (hab : sdNext M₂ M₁ a = some b) :
    sdOrbit (sdNext M₁ M₂) x k = some b := by
  obtain ⟨u, hu, hua⟩ := Option.bind_eq_some_iff.mp hk
  exact (Option.some.inj (((sdNext_eq_some_iff_rev h₁ h₂).mp hua).symm.trans hab)) ▸ hu

private theorem sdOrbit_inj_of_no_ret (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x₀ : Fin n ⊕ Fin n} {B : ℕ} (hsome : ∀ i < B, sdOrbit (sdNext M₁ M₂) x₀ i ≠ none)
    (hnoret : ∀ r, 0 < r → r < B → sdOrbit (sdNext M₁ M₂) x₀ r ≠ some x₀) :
    ∀ i < B, ∀ j < B, sdOrbit (sdNext M₁ M₂) x₀ i = sdOrbit (sdNext M₁ M₂) x₀ j → i = j := by
  intro i hi j hj hij
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp (hsome i hi)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (sdOrbit_shift_eq h₁ h₂ hlt.le hw (hij ▸ hw))
      (hnoret (j - i) (by omega) (by omega))
  · rfl
  · exact absurd (sdOrbit_shift_eq h₁ h₂ hgt.le (hij ▸ hw) hw)
      (hnoret (i - j) (by omega) (by omega))

private theorem sdOrbit_exists_pos_ret (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x₀ : Fin n ⊕ Fin n} (hne : ∀ m, sdOrbit (sdNext M₁ M₂) x₀ m ≠ none) :
    ∃ p, 0 < p ∧ sdOrbit (sdNext M₁ M₂) x₀ p = some x₀ := by
  let val : ℕ → Fin n ⊕ Fin n :=
    fun m => (sdOrbit (sdNext M₁ M₂) x₀ m).get (Option.isSome_iff_ne_none.mpr (hne m))
  obtain ⟨i, j, hij, hval⟩ := Finite.exists_ne_map_eq_of_infinite val
  have hi : sdOrbit (sdNext M₁ M₂) x₀ i = some (val i) := (Option.some_get _).symm
  have hj : sdOrbit (sdNext M₁ M₂) x₀ j = some (val i) := hval ▸ (Option.some_get _).symm
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨j - i, by omega, sdOrbit_shift_eq h₁ h₂ hlt.le hi hj⟩
  · exact ⟨i - j, by omega, sdOrbit_shift_eq h₁ h₂ hgt.le hj hi⟩

/-- An orbit starting from a source (`sdNext M₂ M₁ x₀ = none`) never returns to `x₀`. -/
theorem sdOrbit_no_ret_of_source {x₀ : Fin n ⊕ Fin n} (hsrc : sdNext M₂ M₁ x₀ = none) {m : ℕ}
    (hm : 0 < m) : sdOrbit (sdNext M₁ M₂) x₀ m ≠ some x₀ := by
  intro heq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨u, -, hux⟩ := Option.bind_eq_some_iff.mp heq
  cases u with
  | inl i =>
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp hux
    rw [sdNext_inr, Option.map_eq_none_iff, matchLeft_eq_none_iff, mem_rightVerts] at hsrc
    exact hsrc ⟨i, of_decide_eq_true
      (List.find?_some (p := fun j => decide ((i, j) ∈ M₁ \ M₂)) hj)⟩
  | inr j =>
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hux
    rw [sdNext_inl, Option.map_eq_none_iff, matchRight_eq_none_iff, mem_leftVerts] at hsrc
    exact hsrc ⟨j, of_decide_eq_true
      (List.find?_some (p := fun i => decide ((i, j) ∈ M₂ \ M₁)) hi)⟩

/-- An orbit starting from a source eventually terminates at `none`. -/
theorem sdOrbit_exists_none_of_source (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x₀ : Fin n ⊕ Fin n} (hsrc : sdNext M₂ M₁ x₀ = none) :
    ∃ m, sdOrbit (sdNext M₁ M₂) x₀ m = none := by
  by_contra h
  push Not at h
  obtain ⟨p, hp, hret⟩ := sdOrbit_exists_pos_ret h₁ h₂ h
  exact sdOrbit_no_ret_of_source hsrc hp hret

/-- **Path component of a source:** if `x₀` has no incoming `sdNext` arc and has an outgoing arc,
its connected component in `sdGraph M₁ M₂` is a simple alternating path from `x₀` to a unique
sink `t`, containing no other sources or sinks. -/
theorem sdComponent_of_source (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x₀ : Fin n ⊕ Fin n} (hsrc : sdNext M₂ M₁ x₀ = none) (hout : sdNext M₁ M₂ x₀ ≠ none) :
    ∃ (L : ℕ) (t : Fin n ⊕ Fin n), 1 ≤ L ∧ sdOrbit (sdNext M₁ M₂) x₀ L = some t ∧
      sdNext M₁ M₂ t = none ∧ sdNext M₂ M₁ t ≠ none ∧
      (∀ i ≤ L, ∀ j ≤ L,
        sdOrbit (sdNext M₁ M₂) x₀ i = sdOrbit (sdNext M₁ M₂) x₀ j → i = j) ∧
      (∀ w, (sdGraph M₁ M₂).Reachable x₀ w ↔
        ∃ k ≤ L, sdOrbit (sdNext M₁ M₂) x₀ k = some w) ∧
      (∀ w, (sdGraph M₁ M₂).Reachable x₀ w → sdNext M₂ M₁ w = none → w = x₀) ∧
      (∀ w, (sdGraph M₁ M₂).Reachable x₀ w → sdNext M₁ M₂ w = none → w = t) := by
  classical
  have hex := sdOrbit_exists_none_of_source h₁ h₂ hsrc
  let m := Nat.find hex
  have hm_none : sdOrbit (sdNext M₁ M₂) x₀ m = none := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    rcases (by omega : m = 0 ∨ m = 1) with h0 | h1
    · exact Option.some_ne_none x₀ (by simpa only [h0, sdOrbit_zero] using hm_none)
    · exact hout (by simpa only [h1, sdOrbit_succ, sdOrbit_zero, Option.bind_some] using hm_none)
  let L := m - 1
  obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (Nat.find_min hex (by omega : L < m))
  have ht_sink : sdNext M₁ M₂ t = none := by
    have hs := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm ▸ hm_none
    rwa [sdOrbit_succ, ht, Option.bind_some] at hs
  have hreach : ∀ w, (sdGraph M₁ M₂).Reachable x₀ w ↔
      ∃ k ≤ L, sdOrbit (sdNext M₁ M₂) x₀ k = some w := fun w =>
    ⟨fun hr => mem_of_reachable_of_closed (S := {u | ∃ k ≤ L, sdOrbit (sdNext M₁ M₂) x₀ k = some u})
      (fun a ⟨k, hkL, hka⟩ b hab => by
        rcases (sdGraph_adj_iff_sdNext h₁ h₂).mp hab with hfwd | hrev
        · have hklt : k < L := lt_of_le_of_ne hkL fun heq => by
            cases (heq ▸ hka).symm.trans ht
            exact Option.some_ne_none b (ht_sink ▸ hfwd).symm
          exact ⟨k + 1, by omega, by rw [sdOrbit_succ, hka, Option.bind_some, hfwd]⟩
        · cases k with
          | zero =>
            cases hka
            exact absurd (hsrc ▸ hrev) (Option.some_ne_none b).symm
          | succ k' => exact ⟨k', by omega, sdOrbit_prev_of_succ h₁ h₂ hka hrev⟩)
      ⟨0, by omega, rfl⟩ hr, fun ⟨k, _, hk⟩ => sdOrbit_reachable x₀ k hk⟩
  refine ⟨L, t, by omega, ht, ht_sink, ?_,
    fun i hi j hj => sdOrbit_inj_of_no_ret h₁ h₂ (fun _ hr => Nat.find_min hex (by omega))
      (fun _ hr _ => sdOrbit_no_ret_of_source hsrc hr) i (by omega) j (by omega),
    hreach, fun w hr hw_src => ?_, fun w hr hw_sink => ?_⟩
  · obtain ⟨L', hL'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
    obtain ⟨u, -, hut⟩ := Option.bind_eq_some_iff.mp (hL' ▸ ht)
    exact (sdNext_eq_some_iff_rev h₁ h₂).mp hut ▸ Option.some_ne_none u
  · obtain ⟨k, _, hk⟩ := (hreach w).mp hr
    cases k with
    | zero => exact (Option.some.inj hk).symm
    | succ _ =>
      obtain ⟨u, -, huw⟩ := Option.bind_eq_some_iff.mp hk
      exact absurd (hw_src ▸ (sdNext_eq_some_iff_rev h₁ h₂).mp huw) (Option.some_ne_none u).symm
  · obtain ⟨k, hkL, hk⟩ := (hreach w).mp hr
    by_cases hkeq : k = L
    · exact Option.some.inj (hk.symm.trans (hkeq ▸ ht))
    · exact absurd (by rw [sdOrbit_succ, hk, Option.bind_some, hw_sink])
        (Nat.find_min hex (by omega : k + 1 < m))

/-- If no vertex in the component of `x₀` is a source, then the orbit never hits `none`. -/
theorem sdOrbit_ne_none_of_no_source (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x₀ : Fin n ⊕ Fin n} (hnosrc : ∀ w, (sdGraph M₁ M₂).Reachable x₀ w → sdNext M₂ M₁ w ≠ none) :
    ∀ m, sdOrbit (sdNext M₁ M₂) x₀ m ≠ none := by
  let C := {w : Fin n ⊕ Fin n // (sdGraph M₁ M₂).Reachable x₀ w}
  have hg_mem : ∀ w : C, ∃ u : C, sdNext M₂ M₁ w.val = some u.val := fun w => by
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp (hnosrc w.val w.property)
    exact ⟨⟨u, w.property.trans (SimpleGraph.Adj.reachable
      ((sdGraph_adj_iff_sdNext h₁ h₂).mpr (Or.inr hu)))⟩, hu⟩
  choose g hg using hg_mem
  have hgsurj : Function.Surjective g := Finite.injective_iff_surjective.mp fun w₁ w₂ heq =>
    Subtype.ext (Option.some.inj (((sdNext_eq_some_iff_rev h₁ h₂).mpr (hg w₁)).symm.trans
      ((sdNext_eq_some_iff_rev h₁ h₂).mpr (heq ▸ hg w₂))))
  intro m
  induction m with
  | zero => exact Option.some_ne_none x₀
  | succ m ih =>
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp ih
    obtain ⟨u, hu⟩ := hgsurj ⟨w, sdOrbit_reachable x₀ m hw⟩
    rw [sdOrbit_succ, hw, Option.bind_some, (sdNext_eq_some_iff_rev h₁ h₂).mpr (hu ▸ hg u)]
    exact Option.some_ne_none u.val

/-- **Even-cycle component with no source:** if every vertex in the connected component of `x₀` has
an incoming `sdNext` arc, the component is a simple alternating even-length cycle of period
`2 * k` (`1 ≤ k`). -/
theorem sdComponent_of_no_source (h₁ : IsBipartiteMatching M₁) (h₂ : IsBipartiteMatching M₂)
    {x₀ : Fin n ⊕ Fin n} (hnosrc : ∀ w, (sdGraph M₁ M₂).Reachable x₀ w → sdNext M₂ M₁ w ≠ none) :
    ∃ k : ℕ, 1 ≤ k ∧ sdOrbit (sdNext M₁ M₂) x₀ (2 * k) = some x₀ ∧
      (∀ i < 2 * k, ∀ j < 2 * k,
        sdOrbit (sdNext M₁ M₂) x₀ i = sdOrbit (sdNext M₁ M₂) x₀ j → i = j) ∧
      (∀ w, (sdGraph M₁ M₂).Reachable x₀ w ↔
        ∃ m < 2 * k, sdOrbit (sdNext M₁ M₂) x₀ m = some w) := by
  classical
  have hne := sdOrbit_ne_none_of_no_source h₁ h₂ hnosrc
  have hex := sdOrbit_exists_pos_ret h₁ h₂ hne
  let P := Nat.find hex
  obtain ⟨hP_pos, hP_ret⟩ := Nat.find_spec hex
  obtain ⟨k, hk⟩ : Even P := by
    have := sdOrbit_isLeft_iff x₀ P hP_ret
    tauto
  have hret2k : sdOrbit (sdNext M₁ M₂) x₀ (2 * k) = some x₀ := (by omega : P = 2 * k) ▸ hP_ret
  refine ⟨k, by omega, hret2k,
    sdOrbit_inj_of_no_ret h₁ h₂ (fun i _ => hne i)
      (fun r hr hlt h => Nat.find_min hex (by omega : r < P) ⟨hr, h⟩),
    fun w => ⟨fun hr => mem_of_reachable_of_closed
      (S := {u | ∃ m < 2 * k, sdOrbit (sdNext M₁ M₂) x₀ m = some u})
      (fun a ⟨m, hmP, hma⟩ b hab => by
        rcases (sdGraph_adj_iff_sdNext h₁ h₂).mp hab with hfwd | hrev
        · by_cases hlast : m + 1 = 2 * k
          · have hwrap := (show sdOrbit (sdNext M₁ M₂) x₀ (m + 1) = some b by
              rw [sdOrbit_succ, hma, Option.bind_some, hfwd]).symm.trans (hlast ▸ hret2k)
            exact ⟨0, by omega, by rw [sdOrbit_zero, Option.some.inj hwrap]⟩
          · exact ⟨m + 1, by omega, by rw [sdOrbit_succ, hma, Option.bind_some, hfwd]⟩
        · cases m with
          | zero =>
            cases hma
            exact ⟨2 * k - 1, by omega, sdOrbit_prev_of_succ h₁ h₂
              ((Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)).symm ▸ hret2k) hrev⟩
          | succ m' => exact ⟨m', by omega, sdOrbit_prev_of_succ h₁ h₂ hma hrev⟩)
      ⟨0, by omega, rfl⟩ hr, fun ⟨m, _, hm⟩ => sdOrbit_reachable x₀ m hm⟩⟩

/-- The edges of `M₁ ∆ M₂` whose left endpoint satisfies a vertex predicate `S`. -/
@[expose] def sdFlipEdges (M₁ M₂ : Finset (Fin n × Fin n)) (S : Fin n ⊕ Fin n → Prop)
    [DecidablePred S] : Finset (Fin n × Fin n) := (M₁ ∆ M₂).filter fun e => S (.inl e.1)

theorem mem_symmDiff_flip_left (M₁ M₂ : Finset (Fin n × Fin n)) (S : Fin n ⊕ Fin n → Prop)
    [DecidablePred S] (i j : Fin n) :
    (i, j) ∈ M₁ ∆ sdFlipEdges M₁ M₂ S ↔ if S (.inl i) then (i, j) ∈ M₂ else (i, j) ∈ M₁ := by
  simp only [sdFlipEdges, Finset.mem_symmDiff, Finset.mem_filter]
  split_ifs with hS <;> tauto

theorem mem_symmDiff_flip_right {S : Fin n ⊕ Fin n → Prop} [DecidablePred S]
    (hclosed : ∀ x y, S x → (sdGraph M₁ M₂).Adj x y → S y) (i j : Fin n) :
    (i, j) ∈ M₁ ∆ sdFlipEdges M₁ M₂ S ↔ if S (.inr j) then (i, j) ∈ M₂ else (i, j) ∈ M₁ := by
  rw [mem_symmDiff_flip_left]
  by_cases hsd : (i, j) ∈ M₁ ∆ M₂
  · simp only [show S (.inl i) ↔ S (.inr j) from
      ⟨fun h => hclosed _ _ h hsd, fun h => hclosed _ _ h hsd⟩]
  · rw [Finset.mem_symmDiff] at hsd
    split_ifs <;> tauto

/-- Flipping `M₁` along any `sdGraph M₁ M₂`-closed vertex set preserves the bipartite matching
property. -/
theorem isBipartiteMatching_symmDiff_flip (h₁ : IsBipartiteMatching M₁)
    (h₂ : IsBipartiteMatching M₂) {S : Fin n ⊕ Fin n → Prop} [DecidablePred S]
    (hclosed : ∀ x y, S x → (sdGraph M₁ M₂).Adj x y → S y) :
    IsBipartiteMatching (M₁ ∆ sdFlipEdges M₁ M₂ S) := by
  refine ⟨fun ⟨_, _⟩ hm₁ ⟨_, _⟩ hm₂ heq => ?_, fun ⟨_, _⟩ hm₁ ⟨_, _⟩ hm₂ heq => ?_⟩
  · cases heq
    rw [mem_symmDiff_flip_left] at hm₁ hm₂
    split_ifs at hm₁ hm₂ <;> [exact h₂.1 _ hm₁ _ hm₂ rfl; exact h₁.1 _ hm₁ _ hm₂ rfl]
  · cases heq
    rw [mem_symmDiff_flip_right hclosed] at hm₁ hm₂
    split_ifs at hm₁ hm₂ <;> [exact h₂.2 _ hm₁ _ hm₂ rfl; exact h₁.2 _ hm₁ _ hm₂ rfl]

theorem mem_leftVerts_symmDiff_flip (M₁ M₂ : Finset (Fin n × Fin n)) (S : Fin n ⊕ Fin n → Prop)
    [DecidablePred S] (i : Fin n) :
    i ∈ leftVerts (M₁ ∆ sdFlipEdges M₁ M₂ S) ↔
      if S (.inl i) then i ∈ leftVerts M₂ else i ∈ leftVerts M₁ := by
  simp only [mem_leftVerts, mem_symmDiff_flip_left]
  split_ifs <;> rfl

theorem mem_rightVerts_symmDiff_flip {S : Fin n ⊕ Fin n → Prop} [DecidablePred S]
    (hclosed : ∀ x y, S x → (sdGraph M₁ M₂).Adj x y → S y) (j : Fin n) :
    j ∈ rightVerts (M₁ ∆ sdFlipEdges M₁ M₂ S) ↔
      if S (.inr j) then j ∈ rightVerts M₂ else j ∈ rightVerts M₁ := by
  simp only [mem_rightVerts, mem_symmDiff_flip_right hclosed]
  split_ifs <;> rfl

/-- The edges of `M₁ ∆ M₂` in the connected component of `x₀` in `sdGraph M₁ M₂`. -/
@[expose] noncomputable def sdCompEdges (M₁ M₂ : Finset (Fin n × Fin n)) (x₀ : Fin n ⊕ Fin n) :
    Finset (Fin n × Fin n) :=
  @sdFlipEdges n M₁ M₂ ((sdGraph M₁ M₂).Reachable x₀) (Classical.decPred _)

theorem sdCompEdges_eq_of_symmDiff_eq {M₁' M₂' : Finset (Fin n × Fin n)}
    (h : M₁ ∆ M₂ = M₁' ∆ M₂') (x₀ : Fin n ⊕ Fin n) :
    sdCompEdges M₁ M₂ x₀ = sdCompEdges M₁' M₂' x₀ := by
  ext e
  simp only [sdCompEdges, sdFlipEdges, Finset.mem_filter, h, sdGraph_eq_of_symmDiff_eq h]

theorem sdCompEdges_comm (M₁ M₂ : Finset (Fin n × Fin n)) (x₀ : Fin n ⊕ Fin n) :
    sdCompEdges M₁ M₂ x₀ = sdCompEdges M₂ M₁ x₀ :=
  sdCompEdges_eq_of_symmDiff_eq (symmDiff_comm M₁ M₂) x₀

theorem mem_leftVerts_sdCompEdges (x₀ : Fin n ⊕ Fin n) (i : Fin n) :
    i ∈ leftVerts (M₁ ∆ sdCompEdges M₁ M₂ x₀) ↔
      @ite _ ((sdGraph M₁ M₂).Reachable x₀ (.inl i)) (Classical.propDecidable _)
        (i ∈ leftVerts M₂) (i ∈ leftVerts M₁) :=
  @mem_leftVerts_symmDiff_flip n M₁ M₂ _ (Classical.decPred _) i

theorem mem_rightVerts_sdCompEdges (x₀ : Fin n ⊕ Fin n) (j : Fin n) :
    j ∈ rightVerts (M₁ ∆ sdCompEdges M₁ M₂ x₀) ↔
      @ite _ ((sdGraph M₁ M₂).Reachable x₀ (.inr j)) (Classical.propDecidable _)
        (j ∈ rightVerts M₂) (j ∈ rightVerts M₁) :=
  @mem_rightVerts_symmDiff_flip n M₁ M₂ _ (Classical.decPred _)
    (fun _ _ ha hab => ha.trans hab.reachable) j

theorem mem_leftVerts_sdCompEdges_right (x₀ : Fin n ⊕ Fin n) (i : Fin n) :
    i ∈ leftVerts (M₂ ∆ sdCompEdges M₁ M₂ x₀) ↔
      @ite _ ((sdGraph M₁ M₂).Reachable x₀ (.inl i)) (Classical.propDecidable _)
        (i ∈ leftVerts M₁) (i ∈ leftVerts M₂) := by
  rw [sdCompEdges_comm, mem_leftVerts_sdCompEdges, sdGraph_comm]

theorem mem_rightVerts_sdCompEdges_right (x₀ : Fin n ⊕ Fin n) (j : Fin n) :
    j ∈ rightVerts (M₂ ∆ sdCompEdges M₁ M₂ x₀) ↔
      @ite _ ((sdGraph M₁ M₂).Reachable x₀ (.inr j)) (Classical.propDecidable _)
        (j ∈ rightVerts M₁) (j ∈ rightVerts M₂) := by
  rw [sdCompEdges_comm, mem_rightVerts_sdCompEdges, sdGraph_comm]

/-- Swapping any subset `E ⊆ M₁ ∆ M₂` between `M₁` and `M₂` preserves the product of edge
activities. -/
theorem prod_symmDiff_flip {E : Finset (Fin n × Fin n)} (hE : E ⊆ M₁ ∆ M₂)
    (lam : Fin n → Fin n → ℝ) :
    (∏ e ∈ M₁ ∆ E, lam e.1 e.2) * (∏ e ∈ M₂ ∆ E, lam e.1 e.2) =
      (∏ e ∈ M₁, lam e.1 e.2) * (∏ e ∈ M₂, lam e.1 e.2) := by
  have hdecomp (A B : Finset (Fin n × Fin n)) (h : E ⊆ A ∆ B) : A ∆ E = (A \ E) ∪ (B ∩ E) := by
    ext e
    have := @h e
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter] at *
    tauto
  have hd (A B : Finset (Fin n × Fin n)) : Disjoint (A \ E) (B ∩ E) :=
    Finset.disjoint_left.mpr fun _ ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2
  have hsplit (A : Finset (Fin n × Fin n)) :
      (∏ e ∈ A \ E, lam e.1 e.2) * (∏ e ∈ A ∩ E, lam e.1 e.2) = ∏ e ∈ A, lam e.1 e.2 := by
    rw [← Finset.prod_union (hd A A), Finset.sdiff_union_inter]
  rw [hdecomp M₁ M₂ hE, hdecomp M₂ M₁ (symmDiff_comm M₁ M₂ ▸ hE), Finset.prod_union (hd M₁ M₂),
    Finset.prod_union (hd M₂ M₁), ← hsplit M₁, ← hsplit M₂]
  ring

end SymmDiffDecomposition

/-! ### JSV Lemma 6 and Corollary 7 -/

section Lemma6AndCor7

variable {n : ℕ} {lam : Fin n → Fin n → ℝ}

/-- **JSV Lemma 6(i)** — ECCC TR00-079 (dated 19 July 2000, published 21 September 2000),
Section 4, Lemma 6(i), p. 13 (full-proof preprint of [JerrumSinclairVigoda2004]):
`lam u v * λ(ℳ(u, v)) ≤ λ(ℳ)` for all nonnegative edge activities `lam` and all `u, v : Fin n`. -/
theorem mul_totalNearActivity_le_totalPerfectActivity (hlam : ∀ i j, 0 ≤ lam i j) (u v : Fin n) :
    lam u v * totalNearActivity lam u v ≤ totalPerfectActivity lam := by
  rw [← sum_activity_perfectMatchings_mem_edge, totalPerfectActivity]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun M _ _ => activity_nonneg hlam M

private theorem sdNext_none_rev_of_edge {M₁ M₂ : Finset (Fin n × Fin n)}
    {f g : Option (Fin n ⊕ Fin n)} {mk : Fin n → Fin n × Fin n} {emb : Fin n → Fin n ⊕ Fin n}
    (hf : f = none) (huniq : ∀ a b, mk a ∈ M₂ → mk b ∈ M₂ → a = b) (hex : ∃ a, mk a ∈ M₁)
    (hf_iff : ∀ {y}, f = some y ↔ ∃ a, y = emb a ∧ mk a ∈ M₁ \ M₂)
    (hg_iff : ∀ {y}, g = some y ↔ ∃ a, y = emb a ∧ mk a ∈ M₂ \ M₁) : g = none :=
  Option.eq_none_iff_forall_ne_some.mpr fun _ hy =>
    let ⟨a₀, ha₀⟩ := hex
    have h₂ : mk a₀ ∈ M₂ := Classical.byContradiction fun hn =>
      Option.some_ne_none (emb a₀) (hf ▸ hf_iff.mpr ⟨a₀, rfl, mem_sdiff.mpr ⟨ha₀, hn⟩⟩).symm
    let ⟨a, _, hm⟩ := hg_iff.mp hy
    (mem_sdiff.mp hm).2 (huniq a a₀ (mem_sdiff.mp hm).1 h₂ ▸ ha₀)

private theorem sdNext_none_of_hole_and_sink {M₁ M₂ : JSVState n} {u y v z : Fin n}
    (h₁ : M₁.HasHoles u z) (h₂ : M₂.HasHoles y v) :
    ∀ (w : Fin n ⊕ Fin n), sdNext M₁.edges M₂.edges w = none →
      w = .inl u ∨ w = .inr v ∨ sdNext M₂.edges M₁.edges w = none
  | .inl i, hw =>
    if hiu : i = u then Or.inl (congrArg Sum.inl hiu) else Or.inr <| Or.inr <|
      sdNext_none_rev_of_edge hw (fun _ _ => M₂.isMatching.eq_right_of_mem)
        (mem_leftVerts.mp ((M₁.mem_leftVerts_iff_ne_of_hasHoles h₁ i).mpr hiu))
        (sdNext_eq_some_iff_inl M₁.isMatching) (sdNext_eq_some_iff_inl M₂.isMatching)
  | .inr j, hw =>
    if hjv : j = v then Or.inr (Or.inl (congrArg Sum.inr hjv)) else Or.inr <| Or.inr <|
      sdNext_none_rev_of_edge hw (fun _ _ => M₁.isMatching.eq_left_of_mem)
        (mem_rightVerts.mp ((M₂.mem_rightVerts_iff_ne_of_hasHoles h₂ j).mpr hjv))
        (sdNext_eq_some_iff_inr M₂.isMatching) (sdNext_eq_some_iff_inr M₁.isMatching)

private theorem sdReachable_holes_dichotomy {M₁ M₂ : JSVState n} {u y v z : Fin n}
    (h₁ : M₁.HasHoles u z) (h₂ : M₂.HasHoles y v) (huy : u ≠ y) (hvz : v ≠ z) :
    let R := (sdGraph M₁.edges M₂.edges).Reachable
    (R (.inl y) (.inl u) ∧ ¬R (.inl y) (.inr v) ∧ ¬R (.inl y) (.inr z)) ∨
    (R (.inr z) (.inl u) ∧ ¬R (.inr z) (.inl y) ∧ ¬R (.inr z) (.inr v)) := by
  intro R
  have hy_src := sdNext_eq_none_inl_of_notMem (M₂ := M₁.edges) h₂.2.1
  have hz_src := sdNext_eq_none_inr_of_notMem (M₁ := M₂.edges) h₁.2.2
  have hv_sink := sdNext_eq_none_inr_of_notMem (M₁ := M₁.edges) h₂.2.2
  have hy_out : sdNext M₁.edges M₂.edges (.inl y) ≠ none := fun h =>
    let ⟨j, hj⟩ := mem_leftVerts.mp ((M₁.mem_leftVerts_iff_ne_of_hasHoles h₁ y).mpr huy.symm)
    matchRight_eq_none_iff.mp (Option.map_eq_none_iff.mp h)
      (mem_leftVerts.mpr ⟨j, mem_sdiff.mpr ⟨hj, fun hm => h₂.2.1 (mem_leftVerts.mpr ⟨j, hm⟩)⟩⟩)
  have hz_out : sdNext M₁.edges M₂.edges (.inr z) ≠ none := fun h =>
    let ⟨i, hi⟩ := mem_rightVerts.mp ((M₂.mem_rightVerts_iff_ne_of_hasHoles h₂ z).mpr hvz.symm)
    matchLeft_eq_none_iff.mp (Option.map_eq_none_iff.mp h)
      (mem_rightVerts.mpr ⟨i, mem_sdiff.mpr ⟨hi, fun hm => h₁.2.2 (mem_rightVerts.mpr ⟨i, hm⟩)⟩⟩)
  obtain ⟨Ly, ty, -, hty_orb, hty_sink, hty_in, -, -, hy_src', hy_sink'⟩ :=
    sdComponent_of_source M₁.isMatching M₂.isMatching hy_src hy_out
  have hty := sdOrbit_reachable (.inl y) Ly hty_orb
  have hyz : ¬R (.inl y) (.inr z) := fun h => by cases hy_src' (.inr z) h hz_src
  rcases sdNext_none_of_hole_and_sink h₁ h₂ ty hty_sink with rfl | rfl | hbad
  · exact Or.inl ⟨hty, (fun h => by cases hy_sink' (.inr v) h hv_sink), hyz⟩
  · obtain ⟨Lz, tz, -, htz_orb, htz_sink, htz_in, -, -, -, -⟩ :=
      sdComponent_of_source M₁.isMatching M₂.isMatching hz_src hz_out
    have htz := sdOrbit_reachable (.inr z) Lz htz_orb
    have hzv : ¬R (.inr z) (.inr v) := fun h => hyz (hty.trans h.symm)
    rcases sdNext_none_of_hole_and_sink h₁ h₂ tz htz_sink with rfl | rfl | hbad
    · exact Or.inr ⟨htz, fun h => hyz h.symm, hzv⟩
    · exact absurd htz hzv
    · exact absurd hbad htz_in
  · exact absurd hbad hty_in

private noncomputable def IsLemma6Flip (u y v z : Fin n)
    (p q : JSVState n × JSVState n) : Prop :=
  let x₀ : Fin n ⊕ Fin n := if (u, v) ∈ q.1.edges then .inl y else .inr z
  let E := sdCompEdges p.1.edges p.2.edges x₀
  let A := p.1.edges ∆ E
  let B := insert (u, v) (p.2.edges ∆ E)
  q.1.edges = (if (u, v) ∈ q.1.edges then B else A) ∧
  q.2.edges = (if (u, v) ∈ q.1.edges then A else B) ∧
  (u, v) ∉ p.2.edges ∆ E

private theorem sdFlip_near_pair {M₁ M₂ : JSVState n} {u y v z : Fin n} {x₀ : Fin n ⊕ Fin n}
    (h₁ : M₁.HasHoles u z) (h₂ : M₂.HasHoles y v) (lam : Fin n → Fin n → ℝ)
    (hxu : (sdGraph M₁.edges M₂.edges).Reachable x₀ (.inl u))
    (hxv : ¬(sdGraph M₁.edges M₂.edges).Reachable x₀ (.inr v))
    (hcase : (x₀ = .inl y ∧ ¬(sdGraph M₁.edges M₂.edges).Reachable x₀ (.inr z)) ∨
             (x₀ = .inr z ∧ ¬(sdGraph M₁.edges M₂.edges).Reachable x₀ (.inl y))) :
    ∃ q ∈ perfectMatchings n ×ˢ nearPerfectMatchings n y z,
      lam u v * activity lam M₁ * activity lam M₂ = activity lam q.1 * activity lam q.2 ∧
      IsLemma6Flip u y v z (M₁, M₂) q := by
  classical
  let R := (sdGraph M₁.edges M₂.edges).Reachable
  set E := sdCompEdges M₁.edges M₂.edges x₀
  set A := M₁.edges ∆ E
  set B := insert (u, v) (M₂.edges ∆ E)
  have hu2 : u ∉ leftVerts (M₂.edges ∆ E) :=
    (mem_leftVerts_sdCompEdges_right x₀ u).not.mpr (ite_eq_left hxu ▸ h₁.2.1)
  have hv2 : v ∉ rightVerts (M₂.edges ∆ E) :=
    (mem_rightVerts_sdCompEdges_right x₀ v).not.mpr (ite_eq_right hxv ▸ h₂.2.2)
  have hnotB : (u, v) ∉ M₂.edges ∆ E := fun hm => hu2 (mem_leftVerts.mpr ⟨v, hm⟩)
  have hmA : IsBipartiteMatching A := isBipartiteMatching_symmDiff_flip M₁.isMatching
    M₂.isMatching (fun _ _ ha hab => ha.trans hab.reachable)
  have hmB : IsBipartiteMatching B :=
    ((show M₂.edges ∆ E = M₂.edges ∆ sdCompEdges M₂.edges M₁.edges x₀ from
        congrArg _ (sdCompEdges_comm _ _ _)).symm ▸ isBipartiteMatching_symmDiff_flip M₂.isMatching
      M₁.isMatching (fun _ _ ha hab => SimpleGraph.Reachable.trans ha hab.reachable)).insert hu2 hv2
  have hprod : lam u v * activity lam M₁ * activity lam M₂ =
      (∏ e ∈ A, lam e.1 e.2) * (∏ e ∈ B, lam e.1 e.2) := by
    rw [Finset.prod_insert hnotB, activity, activity, mul_assoc,
      ← prod_symmDiff_flip (E := E) (Finset.filter_subset _ (M₁.edges ∆ M₂.edges)) lam]
    ring
  have hnu {i : Fin n} (hn : ¬R x₀ (.inl i)) : i ≠ u := fun h => hn (h ▸ hxu)
  have hlA (i : Fin n) : i ∈ leftVerts A ↔ (R x₀ (.inl i) → i ≠ y) := by
    have := @hnu i
    rw [mem_leftVerts_sdCompEdges, M₁.mem_leftVerts_iff_ne_of_hasHoles h₁,
      M₂.mem_leftVerts_iff_ne_of_hasHoles h₂]
    split_ifs <;> tauto
  have hlB (i : Fin n) : i ∈ leftVerts B ↔ (¬R x₀ (.inl i) → i ≠ y) := by
    have := @hnu i
    rw [leftVerts_insert, Finset.mem_insert, mem_leftVerts_sdCompEdges_right,
      M₁.mem_leftVerts_iff_ne_of_hasHoles h₁, M₂.mem_leftVerts_iff_ne_of_hasHoles h₂]
    split_ifs <;> tauto
  have hcU {S} (hS : IsBipartiteMatching S) (h : ∀ i : Fin n, i ∈ leftVerts S) : S.card = n := by
    rw [← hS.card_leftVerts, Finset.eq_univ_iff_forall.mpr h, Finset.card_univ, Fintype.card_fin]
  have hcE {S} (hS : IsBipartiteMatching S) (h : ∀ i, i ∈ leftVerts S ↔ i ≠ y) : S.card + 1 = n :=
    by rw [← hS.card_leftVerts, show leftVerts S = Finset.univ.erase y from
      Finset.ext fun i => by simp [h], Finset.card_erase_add_one (Finset.mem_univ y),
      Finset.card_univ, Fintype.card_fin]
  rcases hcase with ⟨rfl, hyz⟩ | ⟨rfl, hzy⟩
  · have hcB := hcU hmB fun i => (hlB i).mpr fun hn h => hn (h ▸ .refl _)
    have hcA := hcE hmA fun i => (hlA i).trans ⟨fun h e => h (e ▸ .refl _) e, fun h _ => h⟩
    exact ⟨(⟨B, hmB, Or.inl hcB⟩, ⟨A, hmA, Or.inr hcA⟩),
      Finset.mem_product.mpr ⟨mem_perfectMatchings.mpr hcB, mem_nearPerfectMatchings.mpr ⟨hcA,
        fun h => (hlA y).mp h (.refl _) rfl,
        (mem_rightVerts_sdCompEdges (.inl y) z).not.mpr (ite_eq_right hyz ▸ h₁.2.2)⟩⟩,
      hprod.trans (mul_comm _ _), by simp [IsLemma6Flip, A, B, E, hnotB]⟩
  · have hnotA : (u, v) ∉ A := fun hm => h₂.2.2 <| mem_rightVerts.mpr
      ⟨u, by simpa only [A, E, sdCompEdges, mem_symmDiff_flip_left, ite_eq_left hxu] using hm⟩
    have hcA := hcU hmA fun i => (hlA i).mpr fun hi h => hzy (h ▸ hi)
    have hcB := hcE hmB fun i => (hlB i).trans ⟨fun h e => h (e ▸ hzy) e, fun h _ => h⟩
    have hzB : z ∉ rightVerts B := by
      rw [rightVerts_insert, Finset.mem_insert, not_or, mem_rightVerts_sdCompEdges_right,
        ite_eq_left (.refl _)]
      exact ⟨fun h => hxv (h ▸ .refl _), h₁.2.2⟩
    exact ⟨(⟨A, hmA, Or.inl hcA⟩, ⟨B, hmB, Or.inr hcB⟩),
      Finset.mem_product.mpr ⟨mem_perfectMatchings.mpr hcA,
        mem_nearPerfectMatchings.mpr ⟨hcB, fun h => (hlB y).mp h hzy rfl, hzB⟩⟩,
      hprod, by simp [IsLemma6Flip, A, B, E, hnotA, hnotB]⟩

private theorem eq_of_isLemma6Flip {u y v z : Fin n} {p₁ p₂ q : JSVState n × JSVState n}
    (h₁ : IsLemma6Flip u y v z p₁ q) (h₂ : IsLemma6Flip u y v z p₂ q) : p₁ = p₂ := by
  dsimp only [IsLemma6Flip] at h₁ h₂
  set x₀ : Fin n ⊕ Fin n := if (u, v) ∈ q.1.edges then .inl y else .inr z
  have hAB : (p₁.1.edges ∆ sdCompEdges p₁.1.edges p₁.2.edges x₀ =
      p₂.1.edges ∆ sdCompEdges p₂.1.edges p₂.2.edges x₀) ∧
      insert (u, v) (p₁.2.edges ∆ sdCompEdges p₁.1.edges p₁.2.edges x₀) =
      insert (u, v) (p₂.2.edges ∆ sdCompEdges p₂.1.edges p₂.2.edges x₀) := by
    split_ifs at h₁ h₂
    · exact ⟨h₁.2.1.symm.trans h₂.2.1, h₁.1.symm.trans h₂.1⟩
    · exact ⟨h₁.1.symm.trans h₂.1, h₁.2.1.symm.trans h₂.2.1⟩
  have hb := congrArg (·.erase (u, v)) hAB.2
  rw [Finset.erase_insert h₁.2.2, Finset.erase_insert h₂.2.2] at hb
  have hsd : p₁.1.edges ∆ p₁.2.edges = p₂.1.edges ∆ p₂.2.edges := by
    simpa only [symmDiff_assoc, symmDiff_comm (sdCompEdges _ _ _),
      symmDiff_self, symmDiff_bot] using congrArg₂ symmDiff hAB.1 hb
  have ha := hAB.1
  rw [sdCompEdges_eq_of_symmDiff_eq hsd x₀] at ha hb
  exact Prod.ext (JSVState.ext (symmDiff_left_inj.mp ha)) (JSVState.ext (symmDiff_left_inj.mp hb))

private theorem exists_addEdge_prod_inj (lam : Fin n → Fin n → ℝ) (u v : Fin n)
    (S : Finset (JSVState n)) :
    ∃ g : JSVState n × JSVState n → JSVState n × JSVState n,
      (∀ p ∈ nearPerfectMatchings n u v ×ˢ S, g p ∈ perfectMatchings n ×ˢ S) ∧
      Set.InjOn g ↑(nearPerfectMatchings n u v ×ˢ S) ∧
      ∀ p ∈ nearPerfectMatchings n u v ×ˢ S,
        lam u v * activity lam p.1 * activity lam p.2 =
          activity lam (g p).1 * activity lam (g p).2 :=
  ⟨fun p => (if h : p.1.HasHoles u v then p.1.addEdge h else JSVState.idState n, p.2),
    fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
      have hh := mem_nearPerfectMatchings.mp h1
      exact Finset.mem_product.mpr ⟨by simp only [dite_eq_left hh, mem_perfectMatchings,
        p.1.isPerfect_addEdge hh], h2⟩,
    fun p₁ h₁ p₂ h₂ heq => by
      have hh₁ := mem_nearPerfectMatchings.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₁)).1
      have hh₂ := mem_nearPerfectMatchings.mp (Finset.mem_product.mp (Finset.mem_coe.mp h₂)).1
      have ⟨he1, he2⟩ := Prod.mk.inj heq
      simp only [dite_eq_left hh₁, dite_eq_left hh₂] at he1
      exact Prod.ext (JSVState.addEdge_inj hh₁ hh₂ he1) he2,
    fun p hp => by
      have hh := mem_nearPerfectMatchings.mp (Finset.mem_product.mp hp).1
      simp only [dite_eq_left hh, activity_addEdge]⟩

/-- **Activity-preserving injection for JSV Lemma 6(ii)** — ECCC TR00-079 (dated 19 July 2000,
published 21 September 2000), Section 4, Lemma 6(ii), p. 14 (full-proof preprint of
[JerrumSinclairVigoda2004]): for all `u, y, v, z : Fin n`, there exists an injective map from
`ℳ(u, z) × ℳ(y, v)` into `ℳ × ℳ(y, z)` preserving
`lam u v * activity lam M₁ * activity lam M₂`. -/
theorem exists_inj_near_pair_to_perfect_near (lam : Fin n → Fin n → ℝ) (u y v z : Fin n) :
    ∃ g : JSVState n × JSVState n → JSVState n × JSVState n,
      (∀ p ∈ nearPerfectMatchings n u z ×ˢ nearPerfectMatchings n y v,
        g p ∈ perfectMatchings n ×ˢ nearPerfectMatchings n y z) ∧
      Set.InjOn g ↑(nearPerfectMatchings n u z ×ˢ nearPerfectMatchings n y v) ∧
      ∀ p ∈ nearPerfectMatchings n u z ×ˢ nearPerfectMatchings n y v,
        lam u v * activity lam p.1 * activity lam p.2 =
          activity lam (g p).1 * activity lam (g p).2 := by
  classical
  set dom := nearPerfectMatchings n u z ×ˢ nearPerfectMatchings n y v
  set cod := perfectMatchings n ×ˢ nearPerfectMatchings n y z
  by_cases huy : u = y
  · subst huy
    obtain ⟨g, hm, hi, ha⟩ := exists_addEdge_prod_inj lam u v (nearPerfectMatchings n u z)
    have hsw {p} (hp : p ∈ dom) :
        p.swap ∈ nearPerfectMatchings n u v ×ˢ nearPerfectMatchings n u z :=
      Finset.mem_product.mpr (Finset.mem_product.mp hp).symm
    refine ⟨g ∘ Prod.swap, fun _ hp => hm _ (hsw hp),
      fun _ h₁ _ h₂ heq => Prod.swap_injective (hi (hsw h₁) (hsw h₂) heq), fun p hp => ?_⟩
    rw [Function.comp_apply, ← ha p.swap (hsw hp)]
    dsimp only [Prod.swap]
    ring
  by_cases hvz : v = z
  · subst hvz
    exact exists_addEdge_prod_inj lam u v (nearPerfectMatchings n y v)
  have hex : ∀ p ∈ dom, ∃ q ∈ cod,
      lam u v * activity lam p.1 * activity lam p.2 = activity lam q.1 * activity lam q.2 ∧
      IsLemma6Flip u y v z p q := fun p hp => by
    rw [Finset.mem_product, mem_nearPerfectMatchings, mem_nearPerfectMatchings] at hp
    rcases sdReachable_holes_dichotomy hp.1 hp.2 huy hvz with ⟨hyu, hyv, hyz⟩ | ⟨hzu, hzy, hzv⟩
    · exact sdFlip_near_pair hp.1 hp.2 lam hyu hyv (Or.inl ⟨rfl, hyz⟩)
    · exact sdFlip_near_pair hp.1 hp.2 lam hzu hzv (Or.inr ⟨rfl, hzy⟩)
  choose f hf_mem hf_act hf_rec using hex
  refine ⟨fun p => if hp : p ∈ dom then f p hp else (JSVState.idState n, JSVState.idState n),
    fun p hp => by simpa only [dite_eq_left hp] using hf_mem p hp,
    fun p₁ hp₁ p₂ hp₂ heq => by
      simp only [Finset.mem_coe] at hp₁ hp₂
      simp only [dite_eq_left hp₁, dite_eq_left hp₂] at heq
      exact eq_of_isLemma6Flip (heq ▸ hf_rec p₁ hp₁) (hf_rec p₂ hp₂),
    fun p hp => by simpa only [dite_eq_left hp] using hf_act p hp⟩

/-- **JSV Lemma 6(ii)** — ECCC TR00-079 (dated 19 July 2000, published 21 September 2000),
Section 4, Lemma 6(ii), p. 14 (full-proof preprint of [JerrumSinclairVigoda2004]):
`lam u v * λ(ℳ(u, z)) * λ(ℳ(y, v)) ≤ λ(ℳ) * λ(ℳ(y, z))` for all nonnegative edge activities `lam`
and all `u, y, v, z : Fin n`. -/
theorem mul_totalNearActivity_mul_le_totalPerfectActivity_mul (hlam : ∀ i j, 0 ≤ lam i j)
    (u y v z : Fin n) :
    lam u v * totalNearActivity lam u z * totalNearActivity lam y v ≤
      totalPerfectActivity lam * totalNearActivity lam y z := by
  obtain ⟨g, hmaps, hinj, hact⟩ := exists_inj_near_pair_to_perfect_near lam u y v z
  let dom := nearPerfectMatchings n u z ×ˢ nearPerfectMatchings n y v
  rw [totalNearActivity, totalNearActivity, totalPerfectActivity, totalNearActivity,
    mul_assoc, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', ← Finset.sum_product']
  calc ∑ p ∈ dom, lam u v * (activity lam p.1 * activity lam p.2)
      = ∑ q ∈ dom.image g, activity lam q.1 * activity lam q.2 := by
        rw [Finset.sum_image fun _ hx _ hy h =>
          hinj (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) h]
        exact Finset.sum_congr rfl fun p hp => by rw [← mul_assoc, hact p hp]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        fun q _ _ => mul_nonneg (activity_nonneg hlam q.1) (activity_nonneg hlam q.2)

/-- **JSV Corollary 7(i)** — ECCC TR00-079 (dated 19 July 2000, published 21 September 2000),
Section 4, Corollary 7(i), p. 14 (full-proof preprint of [JerrumSinclairVigoda2004]):
`lam u v ≤ idealWeight lam u v` for all positive edge activities `lam` and all `u, v : Fin n`. -/
theorem le_idealWeight (hlam : ∀ i j, 0 < lam i j) (u v : Fin n) :
    lam u v ≤ idealWeight lam u v := by
  rw [idealWeight, le_div_iff₀ (totalNearActivity_pos hlam u v)]
  exact mul_totalNearActivity_le_totalPerfectActivity (fun i j => (hlam i j).le) u v

/-- **JSV Corollary 7(ii)** — ECCC TR00-079 (dated 19 July 2000, published 21 September 2000),
Section 4, Corollary 7(ii), p. 14 (full-proof preprint of [JerrumSinclairVigoda2004]):
`lam u v * idealWeight lam y z ≤ idealWeight lam u z * idealWeight lam y v`. -/
theorem mul_idealWeight_le_idealWeight_mul (hlam : ∀ i j, 0 < lam i j) (u y v z : Fin n) :
    lam u v * idealWeight lam y z ≤ idealWeight lam u z * idealWeight lam y v := by
  have h6 :=
    mul_totalNearActivity_mul_le_totalPerfectActivity_mul (fun i j => (hlam i j).le) u y v z
  rw [idealWeight, idealWeight, idealWeight, ← mul_div_assoc, div_mul_div_comm,
    div_le_div_iff₀ (totalNearActivity_pos hlam y z)
      (mul_pos (totalNearActivity_pos hlam u z) (totalNearActivity_pos hlam y v))]
  calc lam u v * totalPerfectActivity lam * (totalNearActivity lam u z * totalNearActivity lam y v)
      = totalPerfectActivity lam *
          (lam u v * totalNearActivity lam u z * totalNearActivity lam y v) := by ring
    _ ≤ totalPerfectActivity lam * (totalPerfectActivity lam * totalNearActivity lam y z) :=
        mul_le_mul_of_nonneg_left h6 (totalPerfectActivity_pos hlam).le
    _ = totalPerfectActivity lam * totalPerfectActivity lam * totalNearActivity lam y z := by ring

/-- **JSV Corollary 7(iii)** — ECCC TR00-079 (dated 19 July 2000, published 21 September 2000),
Section 4, Corollary 7(iii), p. 14 (full-proof preprint of [JerrumSinclairVigoda2004]):
`lam u v * lam y z ≤ idealWeight lam u z * idealWeight lam y v`. -/
theorem mul_le_idealWeight_mul (hlam : ∀ i j, 0 < lam i j) (u y v z : Fin n) :
    lam u v * lam y z ≤ idealWeight lam u z * idealWeight lam y v :=
  (mul_le_mul_of_nonneg_left (le_idealWeight hlam y z) (hlam u v).le).trans
    (mul_idealWeight_le_idealWeight_mul hlam u y v z)

end Lemma6AndCor7

/-! ### Boundary and non-vacuity witnesses -/

private example (lam : Fin 0 → Fin 0 → ℝ) : totalPerfectActivity lam = 1 := by
  rw [totalPerfectActivity_eq_permanent, Matrix.permanent]
  simp

private example :
    let lam : Fin 2 → Fin 2 → ℝ := fun i j =>
      if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 3 else 1
    totalPerfectActivity lam = 7 ∧ totalNearActivity lam 0 0 = 3 ∧ idealWeight lam 0 0 = 7 / 3 := by
  intro lam
  have hperm : totalPerfectActivity lam = 7 := by
    rw [totalPerfectActivity_eq_permanent, Matrix.permanent]
    have h2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    rw [h2, Finset.sum_pair (by decide), Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num [lam]
  have hnear : totalNearActivity lam 0 0 = 3 := by
    have hset : perfectMatchings 2 = {JSVState.ofPerm 1, JSVState.ofPerm (Equiv.swap 0 1)} := by
      ext M
      simp only [mem_perfectMatchings, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hp => ?_, fun h => ?_⟩
      · obtain ⟨σ, rfl⟩ := exists_ofPerm_of_isPerfect hp
        exact ((by decide : ∀ τ : Equiv.Perm (Fin 2), τ = 1 ∨ τ = Equiv.swap 0 1) σ).imp
          (congrArg _) (congrArg _)
      · rcases h with rfl | rfl <;> exact JSVState.isPerfect_ofPerm _
    have hcard : lam 0 0 * totalNearActivity lam 0 0 = 6 := by
      rw [← sum_activity_perfectMatchings_mem_edge, hset, Finset.filter_insert,
        Finset.filter_singleton, ite_eq_left ((JSVState.mem_edges_ofPerm 1 0 0).mpr rfl),
        ite_eq_right (fun hm => by simpa using (JSVState.mem_edges_ofPerm _ 0 0).mp hm),
        Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero, activity_ofPerm,
        Fin.prod_univ_two]
      norm_num [lam]
    rw [show lam 0 0 = 2 by simp [lam]] at hcard
    linarith
  exact ⟨hperm, hnear, by rw [idealWeight, hperm, hnear]⟩

end Cslib.Probability.MarkovChain.Permanent
