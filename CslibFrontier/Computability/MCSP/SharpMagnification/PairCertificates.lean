/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.MCSP.SharpMagnification
import CslibFrontier.Computability.Circuit.Synthesis
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Combinatorics.SetFamily.Compression.Down
import Mathlib.Tactic.IntervalCases

/-!
# How many examples certify both types of two-variable restrictions?

The critical-path argument used in `SharpMagnification` looks for a pair of variables
on which one of two restriction types is missing. Consider samples that refute this
for every pair by exhibiting a whole square of each type. How small can such samples be?

## Main results

In `Cslib.MCSP.SharpMagnification.PairTest` we prove the following results.

* `obstruction` turns any `Certificate` into an `IsB2Obstruction` at size `2 * n - 3`.
* `optimum` reduces the exact sample budget to covering pairs by triples. Down-compression
  preserves the existence of two squares per pair. We can discard the original labels and
  use the function accepting just the unit vectors on a sample of at most the same size.
* `certificate_card_bound` counts pairs to obtain a lower bound for any certificate.
* `tight` attains it when `n = 2 ^ r - 1`, using the lines of binary projective space.
  A circuit using parity and the nonzero syndrome flag fits that same sample with at most
  `2 * n - 1` gates. Its values outside the sample are unconstrained.

Optimality here concerns this certificate condition. Other obstructions may be smaller.

## References

* [ChenLiYang2022], §4.3–4.4, for the obstruction framework and the two restriction types.
  The sample optimization and fitting circuit are separate derivations.
-/

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean

namespace Cslib.MCSP.SharpMagnification.PairTest

section

variable {α : Type} [DecidableEq α]

/-- A full coordinate face, with its base disjoint from the free coordinates. -/
@[expose] public def Face (D : Finset (Finset α)) (p s : Finset α) : Prop :=
  Disjoint s p ∧ ∀ t ⊆ p, s ∪ t ∈ D

def Twice (D : Finset (Finset α)) : Prop :=
  ∀ i j : α, i ≠ j → ∃ s t, s ≠ t ∧ Face D {i, j} s ∧ Face D {i, j} t

/-- A covering design with block size three and strength two. -/
@[expose] public def Cover (T : Finset (Finset α)) : Prop :=
  (∀ t ∈ T, t.card = 3) ∧ ∀ i j : α, i ≠ j →
    ∃ k, k ≠ i ∧ k ≠ j ∧ ({i, j, k} : Finset α) ∈ T

variable {D : Finset (Finset α)} {p s t : Finset α}

private theorem lower (a : α) (hs : Face D p s) :
    Face (Down.compression a D) p (s.erase a) := by
  refine ⟨hs.1.mono_left (erase_subset _ _), fun u hu => ?_⟩
  by_cases ha : a ∈ p
  · have hna : a ∉ s := fun h => disjoint_left.mp hs.1 h ha
    rw [erase_eq_of_notMem hna]
    refine Down.mem_compression.mpr (.inl ⟨hs.2 u hu, ?_⟩)
    rw [erase_union_distrib, erase_eq_of_notMem hna]
    exact hs.2 _ ((erase_subset a u).trans hu)
  · have hna : a ∉ u := fun h => ha (hu h)
    simpa only [erase_union_distrib, erase_eq_of_notMem hna] using
      (Down.erase_mem_compression (a := a) (hs.2 u hu))

private theorem keep (a : α) (hs : Face D p s) (ht : Face D p t) (hne : s ≠ t)
    (he : s.erase a = t.erase a) : Face (Down.compression a D) p s := by
  refine ⟨hs.1, fun u hu => Down.mem_compression.mpr (.inl ⟨hs.2 u hu, ?_⟩)⟩
  rw [erase_union_distrib]
  by_cases ha : a ∈ s
  · by_cases hb : a ∈ t
    · have hst : s = t := by
        rw [← insert_erase ha, ← insert_erase hb, he]
      exact (hne hst).elim
    rw [he, erase_eq_of_notMem hb]
    exact ht.2 _ ((erase_subset a u).trans hu)
  rw [erase_eq_of_notMem ha]
  exact hs.2 _ ((erase_subset a u).trans hu)

theorem compress (a : α) (h : Twice D) : Twice (Down.compression a D) := by
  intro i j hij
  obtain ⟨s, t, hst, hs, ht⟩ := h i j hij
  by_cases he : s.erase a = t.erase a
  · exact ⟨s, t, hst, keep a hs ht hst he, keep a ht hs hst.symm he.symm⟩
  exact ⟨_, _, he, lower a hs, lower a ht⟩

private theorem down (h : Twice D) (u : Finset α) :
    ∃ E : Finset (Finset α), E.card = D.card ∧ Twice E ∧
      ∀ a ∈ u, ∀ s ∈ E, erase s a ∈ E := by
  induction u using Finset.induction_on with
  | empty => exact ⟨D, rfl, h, by simp⟩
  | @insert a u ha ih =>
    obtain ⟨E, hE, hT, hc⟩ := ih
    refine ⟨Down.compression a E, (Down.card_compression _ _).trans hE, compress a hT, ?_⟩
    intro b hb s hs
    rcases mem_insert.mp hb with rfl | hbu
    · exact Down.erase_mem_compression_of_mem_compression hs
    have hne : b ≠ a := ne_of_mem_of_not_mem hbu ha
    rcases Down.mem_compression.mp hs with ⟨hs, hsa⟩ | ⟨_, hsa⟩
    · exact Down.mem_compression.mpr (.inl ⟨hc b hbu s hs,
        by rw [erase_right_comm]; exact hc b hbu _ hsa⟩)
    have he := hc b hbu _ hsa
    rw [erase_insert_of_ne hne.symm] at he
    have hf := Down.erase_mem_compression (a := a) he
    have hna : a ∉ s := by
      intro h
      rw [insert_eq_of_mem h] at hsa
      contradiction
    have : a ∉ s.erase b := fun h => hna (mem_erase.mp h).2
    simpa only [erase_insert this] using hf

private theorem closed (hc : ∀ a : α, ∀ u ∈ D, erase u a ∈ D)
    (hs : s ∈ D) (ht : t ⊆ s) : t ∈ D := by
  induction s using Finset.strongInductionOn with
  | _ u ih =>
    by_cases h : u ⊆ t
    · rwa [Subset.antisymm ht h]
    obtain ⟨a, ha, hat⟩ := Finset.not_subset.mp h
    exact ih _ (erase_ssubset ha) (hc a u hs) (subset_erase.mpr ⟨ht, hat⟩)

variable [Fintype α]

/-- The bottom three layers of the Boolean cube, augmented by a triple cover. -/
def sample (T : Finset (Finset α)) : Finset (Finset α) :=
  ((univ.powersetCard 0 ∪ univ.powersetCard 1) ∪ univ.powersetCard 2) ∪ T

theorem mem_sample {T : Finset (Finset α)} :
    s ∈ sample T ↔ s.card ≤ 2 ∨ s ∈ T := by
  simp only [sample, mem_union, mem_powersetCard, subset_univ, true_and]
  exact or_congr (by omega) Iff.rfl

theorem sample_size {T : Finset (Finset α)} (h : Cover T) :
    (sample T).card = 1 + Fintype.card α + (Fintype.card α).choose 2 + T.card := by
  unfold sample
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint]
  · simp [card_powersetCard]
  all_goals
    apply disjoint_left.mpr
    intro u hu hv
    simp only [mem_union, mem_powersetCard, subset_univ, true_and] at hu hv
    first | omega | have := h.1 u hv; omega

/-- Down-compression converts *any* two-face test into one in canonical form
on at most the same number of points. Labels need not survive compression. -/
theorem compress_to_cover (hα : 2 ≤ Fintype.card α) (h : Twice D) :
    ∃ T : Finset (Finset α), Cover T ∧ (sample T).card ≤ D.card := by
  obtain ⟨E, hE, hT, hc⟩ := down h univ
  have downE : ∀ {s t : Finset α}, s ∈ E → t ⊆ s → t ∈ E :=
    fun hs ht => closed (fun a => hc a (mem_univ _)) hs ht
  let T := E.filter fun t => t.card = 3
  have triples (i j : α) (hij : i ≠ j) : ∃ k, k ≠ i ∧ k ≠ j ∧ ({i, j, k} : Finset α) ∈ T := by
    obtain ⟨s, t, hst, hs, ht⟩ := hT i j hij
    have ex : ∃ u : Finset α, u.Nonempty ∧ Face E {i, j} u := by
      by_cases h0 : s = ∅
      · exact ⟨t, ne_empty_iff_nonempty.mp (by exact fun he => hst (h0.trans he.symm)), ht⟩
      exact ⟨s, ne_empty_iff_nonempty.mp h0, hs⟩
    obtain ⟨u, ⟨k, hk⟩, hu⟩ := ex
    have hne := disjoint_left.mp hu.1 hk
    simp only [mem_insert, mem_singleton, not_or] at hne
    refine ⟨k, hne.1, hne.2, mem_filter.mpr ⟨downE (hu.2 {i, j} (Finset.Subset.refl _)) ?_, ?_⟩⟩
    · intro a ha
      simp only [union_insert, union_singleton, mem_insert, mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl <;> simp [hk]
    · simp [hij, Ne.symm hne.1, Ne.symm hne.2]
  refine ⟨T, ⟨fun _ ht => (mem_filter.mp ht).2, triples⟩, (le_trans ?_ hE.le)⟩
  apply card_le_card
  intro u hu
  rcases mem_sample.mp hu with hu | hu
  · have hp : ∃ i j : α, i ≠ j ∧ u ⊆ {i, j} := by
      have h2 : 1 < (univ : Finset α).card := by rw [card_univ]; exact hα
      interval_cases hcard : u.card
      · obtain ⟨i, _, j, _, hij⟩ := one_lt_card.mp h2
        exact ⟨i, j, hij, by simp [card_eq_zero.mp hcard]⟩
      · obtain ⟨i, rfl⟩ := card_eq_one.mp hcard
        obtain ⟨j, _, hji⟩ := exists_mem_ne h2 i
        exact ⟨i, j, hji.symm, by simp⟩
      · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hcard
        exact ⟨i, j, hij, Finset.Subset.refl _⟩
    obtain ⟨i, j, hij, hu⟩ := hp
    obtain ⟨k, _, _, hk⟩ := triples i j hij
    exact downE (mem_filter.mp hk).1 (hu.trans (by simp))
  exact (mem_filter.mp hu).1

end

section

variable {n : ℕ}

/-- The bit string with the given support. -/
@[expose] public def bits (s : Finset (Fin n)) : BitString n := fun i => decide (i ∈ s)

theorem bits_inj : Function.Injective (@bits n) := by
  intro s t h
  ext i
  simpa [bits] using Bool.eq_iff_iff.mp (congrFun h i)

/-- Restrict a function to a coordinate square based at the support `s`. -/
@[expose] public def grid (f : BooleanFunction n) (s : Finset (Fin n)) (i j : Fin n) (a b : Bool) :=
  f (Function.update (Function.update (bits s) i a) j b)

/-- A fully observed AND-type and a fully observed XOR-type restriction on every pair. -/
@[expose] public def Certificate (D : Finset (Finset (Fin n))) (f : BooleanFunction n) :=
  ∀ i j : Fin n, i ≠ j →
    (∃ s, Face D {i, j} s ∧ IsAndType (grid f s i j)) ∧
    (∃ t, Face D {i, j} t ∧ IsXorType (grid f t i j))

theorem two_faces {D : Finset (Finset (Fin n))} {f : BooleanFunction n}
    (h : Certificate D f) : Twice D := by
  intro i j hij
  obtain ⟨⟨s, hs, ha⟩, t, ht, hx⟩ := h i j hij
  exact ⟨s, t, fun e => ha (e.symm ▸ hx.1), hs, ht⟩

private theorem cube_eq {s : Finset (Fin n)} {i j : Fin n} (hij : i ≠ j)
    (hs : Disjoint s ({i, j} : Finset _)) (a b : Bool) :
    Function.update (Function.update (bits s) i a) j b =
      bits (s ∪ ((if a then {i} else ∅) ∪ (if b then {j} else ∅))) := by
  have hi : i ∉ s := fun h => disjoint_left.mp hs h (by simp)
  have hj : j ∉ s := fun h => disjoint_left.mp hs h (by simp)
  funext k
  by_cases hki : k = i
  · subst k; cases a <;> cases b <;> simp [bits, hi, hij]
  by_cases hkj : k = j
  · subst k; cases a <;> cases b <;> simp [bits, hj, hij.symm]
  cases a <;> cases b <;> simp [bits, hki, hkj]

/-- A test exhibiting both types is an obstruction at the classical 2n−3 threshold. -/
public theorem obstruction {D : Finset (Finset (Fin n))} {f : BooleanFunction n} (hn : 2 ≤ n)
    (h : Certificate D f) : IsB2Obstruction (2 * n - 3) (D.image bits) f := by
  apply isB2Obstruction_of_pair_restrictions hn
  intro g he i j hij
  have eq (s) (hs : Face D {i, j} s) : grid g s i j = grid f s i j := by
    funext a b
    unfold grid
    rw [cube_eq hij.ne hs.1]
    apply he
    apply mem_image_of_mem
    apply hs.2
    cases a <;> cases b <;> simp
  obtain ⟨⟨s, hs, ha⟩, t, ht, hx⟩ := h i j hij.ne
  rw [← eq s hs] at ha
  rw [← eq t ht] at hx
  exact ⟨⟨bits s, ha⟩, bits t, hx⟩

/-- The only positive points needed are the n unit vectors. -/
@[expose] public def unitLayer (n : ℕ) : BooleanFunction n := fun x => decide (weight x = 1)

theorem unit_on (s : Finset (Fin n)) : unitLayer n (bits s) = decide (s.card = 1) := by
  have he : weight (bits s) = s.card := by
    simp [weight, bits]
  rw [unitLayer, he]

theorem certificate_of_cover {T : Finset (Finset (Fin n))} (h : Cover T) :
    Certificate (sample T) (unitLayer n) := by
  intro i j hij
  obtain ⟨k, hki, hkj, ht⟩ := h.2 i j hij
  have ha : Face (sample T) {i, j} {k} := by
    refine ⟨by simp [hki, hkj], fun u hu => mem_sample.mpr ?_⟩
    by_cases h0 : u = {i, j}
    · right
      rw [h0, show ({k} : Finset _) ∪ {i, j} = {i, j, k} by
        ext
        simp only [mem_union, mem_insert, mem_singleton]
        tauto]
      exact ht
    have hlt := card_lt_card (show u ⊂ {i, j} from ⟨hu, fun h' => h0 (Subset.antisymm hu h')⟩)
    rw [card_pair_eq_two_iff.mpr hij] at hlt
    left
    exact (card_union_le _ _).trans (by rw [card_singleton]; omega)
  have hx : Face (sample T) {i, j} ∅ := by
    refine ⟨by simp, fun u hu => mem_sample.mpr (.inl ?_)⟩
    simpa [hij] using card_le_card hu
  refine ⟨⟨{k}, ha, ?_⟩, ∅, hx, ?_⟩
  · have e : grid (unitLayer n) {k} i j = fun a b => !(a || b) := by
      funext a b
      rw [grid, cube_eq hij ha.1, unit_on]
      cases a <;> cases b <;> simp [hij, hki, hkj, Ne.symm hki]
    rw [e]; decide
  · have e : grid (unitLayer n) ∅ i j = fun a b => a ^^ b := by
      funext a b
      rw [grid, cube_eq hij hx.1, unit_on]
      cases a <;> cases b <;> simp [hij]
    rw [e]; decide

/-- Exact equivalence, without requiring the initial sample to be monotone. -/
public theorem optimum (hn : 2 ≤ n) (b : ℕ) :
    (∃ (D : Finset (Finset (Fin n))) (f : BooleanFunction n), Certificate D f ∧ D.card ≤ b) ↔
    (∃ T : Finset (Finset (Fin n)), Cover T ∧ 1 + n + n.choose 2 + T.card ≤ b) := by
  constructor
  · rintro ⟨D, f, h, hb⟩
    obtain ⟨T, hT, he⟩ := compress_to_cover (by simpa using hn) (two_faces h)
    exact ⟨T, hT, by simpa [sample_size hT] using he.trans hb⟩
  · rintro ⟨T, hT, he⟩
    exact ⟨sample T, unitLayer n, certificate_of_cover hT, by simpa [sample_size hT]⟩

end

section

variable {n : ℕ} {T : Finset (Finset (Fin n))}

private theorem pairs (h : Cover T) :
    T.biUnion (powersetCard 2) = univ.powersetCard 2 := by
  ext p
  simp only [mem_biUnion, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨_, _, _, hp⟩; exact hp
  · intro hp
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hp
    obtain ⟨k, _, _, ht⟩ := h.2 i j hij
    exact ⟨_, ht, by simp, hp⟩

private theorem census (h : Cover T) :
    (∑ t ∈ T, (powersetCard 2 t).card) = 3 * T.card := by
  calc
    _ = ∑ _t ∈ T, 3 := Finset.sum_congr rfl fun t ht => by
      rw [card_powersetCard, h.1 t ht]; decide
    _ = _ := by simp [mul_comm]

theorem pair_count (h : Cover T) : n.choose 2 ≤ 3 * T.card := by
  have he := card_biUnion_le (s := T) (t := powersetCard 2)
  rw [pairs h, card_powersetCard, card_univ, Fintype.card_fin, census h] at he
  exact he

/-- A lower bound even if the labels and backgrounds of the two squares are arbitrary. -/
theorem necessary (hn : 2 ≤ n) {D : Finset (Finset (Fin n))} (h : Twice D) :
    3 * (1 + n) + 4 * n.choose 2 ≤ 3 * D.card := by
  obtain ⟨T, hT, hD⟩ := compress_to_cover (by simpa using hn) h
  rw [sample_size hT, Fintype.card_fin] at hD
  have := pair_count hT
  omega

/-- Counting pairs gives a bound on the number of distinct inputs in any certificate. -/
public theorem certificate_card_bound {D : Finset (Finset (Fin n))} {f : BooleanFunction n}
    (hn : 2 ≤ n) (h : Certificate D f) :
    3 * (1 + n) + 4 * n.choose 2 ≤ 3 * (D.image bits).card := by
  rw [card_image_of_injective _ bits_inj]
  exact necessary hn (two_faces h)

private theorem disjoint_lines {G : Type} [AddCommGroup G]
    (v : Fin n → G) (hi : Function.Injective v) (ht : Cover T)
    (hs : ∀ t ∈ T, ∑ i ∈ t, v i = 0) :
    (T : Set (Finset (Fin n))).PairwiseDisjoint (powersetCard 2) := by
  intro a ha b hb hne
  apply disjoint_left.mpr
  intro p hpa hpb
  obtain ⟨hpa, hp⟩ := mem_powersetCard.mp hpa
  obtain ⟨hpb, _⟩ := mem_powersetCard.mp hpb
  obtain ⟨i, hi'⟩ := card_eq_one.mp (show (a \ p).card = 1 by
    rw [card_sdiff_of_subset hpa, ht.1 a ha, hp])
  obtain ⟨j, hj'⟩ := card_eq_one.mp (show (b \ p).card = 1 by
    rw [card_sdiff_of_subset hpb, ht.1 b hb, hp])
  have hsum := (sum_sdiff (f := v) hpa).trans ((hs a ha).trans
    ((hs b hb).symm.trans (sum_sdiff (f := v) hpb).symm))
  rw [hi', hj', sum_singleton, sum_singleton] at hsum
  have hij := hi (add_right_cancel hsum)
  exact hne (by rw [← union_sdiff_of_subset hpa, ← union_sdiff_of_subset hpb, hi', hj', hij])

/-- Binary projective lines give equality without invoking design existence. -/
theorem steiner (r : ℕ) (hn : n = 2 ^ r - 1) :
    ∃ T : Finset (Finset (Fin n)), Cover T ∧ n.choose 2 = 3 * T.card ∧
      ∃ e : Fin n ≃ {x : Fin r → ZMod 2 // x ≠ 0}, ∀ t ∈ T, ∑ i ∈ t, (e i).val = 0 := by
  let G := Fin r → ZMod 2
  have hcard : Fintype.card (Fin n) = Fintype.card {x : G // x ≠ 0} := by
    rw [Fintype.card_subtype_compl (fun x : G => x = 0)]
    simp [G, ZMod.card, hn]
  let e := Fintype.equivOfCardEq hcard
  let v : Fin n → G := fun i => (e i).val
  have hi : Function.Injective v := fun _ _ h => e.injective (Subtype.ext h)
  have h0 (i) : v i ≠ 0 := (e i).property
  have dbl (x : G) : x + x = 0 := by
    funext i
    exact (show ∀ a : ZMod 2, a + a = 0 by decide) (x i)
  let T := (univ.powersetCard 3).filter (fun t : Finset (Fin n) => ∑ i ∈ t, v i = 0)
  have hT : Cover T := by
    refine ⟨fun t ht => (mem_powersetCard.mp (mem_filter.mp ht).1).2, ?_⟩
    intro i j hij
    have hnz : v i + v j ≠ 0 := by
      intro he
      exact hij (hi (add_right_cancel (he.trans (dbl (v j)).symm)))
    obtain ⟨k, hk⟩ := e.surjective ⟨_, hnz⟩
    have he : v k = v i + v j := congrArg Subtype.val hk
    have hki : k ≠ i := by
      rintro rfl
      exact h0 j (add_left_cancel (he.symm.trans (add_zero _).symm))
    have hkj : k ≠ j := by
      rintro rfl
      exact h0 i (add_right_cancel (he.symm.trans (zero_add _).symm))
    refine ⟨k, hki, hkj, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
      card_eq_three.mpr ⟨i, j, k, hij, hki.symm, hkj.symm, rfl⟩⟩, ?_⟩⟩
    rw [sum_insert (by simp [hij, hki.symm]), sum_pair hkj.symm, ← add_assoc, ← he, dbl]
  refine ⟨T, hT, ?_, e, fun _ ht => (mem_filter.mp ht).2⟩
  have h := card_biUnion (disjoint_lines v hi hT (fun _ ht => (mem_filter.mp ht).2))
  rwa [pairs hT, card_powersetCard, card_univ, Fintype.card_fin, census hT] at h

end

namespace Syndrome

abbrev F := ZMod 2
abbrev G (r : ℕ) := Fin r → F
abbrev B := fullInterpretation (k := 2) (Carrier := Bool)

/- A small circuit fitting the projective test
The two signals synthesized together are parity and the nonzero syndrome flag.
Both halves of the recursion use the same parity sums. -/

variable {r n : ℕ}

private def bit (v : F) := decide (v ≠ 0)
private abbrev X (n : ℕ) := BitString n
private abbrev Signals (n : ℕ) := Set (X n → Bool)

private theorem bin {s : Signals n} {f g : X n → Bool} (op : Bool → Bool → Bool)
    (hf : f ∈ s) (hg : g ∈ s) : Synthesis B s {fun x => op (f x) (g x)} 1 :=
  (Synthesis.of_mem (I := B) hf).binary (Synthesis.of_mem hg)
    (FullOp.fn fun a => op (a 0) (a 1))

private theorem plus {s : Signals n} {f g : X n → F}
    (hf : (fun x => bit (f x)) ∈ s) (hg : (fun x => bit (g x)) ∈ s) :
    Synthesis B s {fun x => bit (f x + g x)} 1 := by
  have e : ∀ a b : F, bit (a + b) = (bit a ^^ bit b) := by decide
  simp only [e]
  exact bin (· ^^ ·) hf hg

private theorem parity {s : Signals n} {ι : Type} (A : ι → X n → F)
    (h : ∀ u, (fun x => bit (A u x)) ∈ s) (D : Finset ι) (hd : D.Nonempty) :
    Synthesis B s {fun x => bit (∑ u ∈ D, A u x)} (D.card - 1) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp at hd
  | @insert i D hi ih =>
    by_cases hn : D.Nonempty
    · have h' := ih hn
      have hf : (fun x => bit (A i x)) ∈ s ∪ {fun x => bit (∑ u ∈ D, A u x)} := .inl (h i)
      have hg : (fun x => bit (∑ u ∈ D, A u x)) ∈ s ∪ {fun x => bit (∑ u ∈ D, A u x)} :=
        .inr rfl
      rw [card_insert_of_notMem hi,
        show D.card + 1 - 1 = D.card - 1 + 1 by have := hn.card_pos; omega]
      simp only [sum_insert hi]
      exact h'.trans (plus hf hg)
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simpa using (Synthesis.of_mem (I := B) (h i))

private def cons (a : F) (u : G r) : G (r + 1) := Fin.cons a u

private theorem splitSum {M : Type} [AddCommMonoid M] (f : G (r + 1) → M) :
    ∑ v, f v = ∑ u : G r, (f (cons 0 u) + f (cons 1 u)) := by
  rw [← (Fin.consEquiv (n := r) (fun _ => F)).sum_comp f, Fintype.sum_prod_type]
  change (∑ i : Fin 2, ∑ u : G r, f (cons i u)) = _
  rw [Fin.sum_univ_two, sum_add_distrib]
  rfl

private theorem cons_zero (a : F) (u : G r) :
    cons a u = 0 ↔ a = 0 ∧ u = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, funext fun i => by simpa [cons] using congrFun h i.succ⟩
  · rintro ⟨rfl, rfl⟩
    funext i
    cases i using Fin.cases <;> simp [cons]

private def low (A : G (r + 1) → X n → F) (u : G r) (x : X n) : F :=
  if u = 0 then 0 else A (cons 0 u) x + A (cons 1 u) x

private def total (A : G r → X n → F) (x : X n) := bit (∑ v, A v x)
private def check (A : G r → X n → F) (x : X n) : Bool :=
  decide ((∑ v, A v x • v) ≠ (0 : G r))

private theorem total_eq (A : G (r + 1) → X n → F) (hz : ∀ x, A 0 x = 0) (x : X n) :
    total A x = bit ((∑ u, low A u x) + A (cons 1 0) x) := by
  unfold total
  rw [splitSum]
  congr 1
  rw [← sum_erase_add _ _ (mem_univ (0 : G r)), ← sum_erase_add _ (fun u => low A u x)
    (mem_univ (0 : G r))]
  have he : cons 0 (0 : G r) = 0 := (cons_zero ..).mpr ⟨rfl, rfl⟩
  simp only [he, hz, zero_add, show low A 0 x = 0 by simp [low], add_zero]
  congr 1
  exact sum_congr rfl fun i hi => by simp [low, (mem_erase.mp hi).1]

private theorem check_eq (A : G (r + 1) → X n → F) (x : X n) :
    check A x = (check (low A) x || bit (∑ u, A (cons 1 u) x)) := by
  have he : ∑ v, A v x • v =
      cons (∑ u, A (cons 1 u) x) (∑ u, low A u x • u) := by
    rw [splitSum]
    funext i
    cases i using Fin.cases with
    | zero => simp [cons]
    | succ i =>
      simp only [cons, Fin.cons_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      apply sum_congr rfl
      intro u _
      by_cases hu : u = 0
      · simp [hu]
      · simp [low, hu, cons, add_mul]
  simp [check, he, cons_zero, bit, Bool.or_comm]


private theorem pair {s : Signals n} (A : G r → X n → F) (hr : 1 ≤ r)
    (hz : ∀ x, A 0 x = 0) (ha : ∀ u ≠ 0, (fun x => bit (A u x)) ∈ s) :
    Synthesis B s {total A, check A} (2 * (2 ^ r - 1) - 2) := by
  induction r, hr using Nat.le_induction generalizing s with
  | base =>
    let i := cons 1 (0 : G 0)
    have hi : i ≠ 0 := by simp [i, cons_zero]
    have he : ∀ u : G 0, u = 0 := fun u => Subsingleton.elim _ _
    have hl (x : X n) : total A x = bit (A i x) := by
      rw [total_eq A hz]
      rw [Fintype.sum_eq_single 0 (fun u hu => (hu (he u)).elim)]
      simp [low, i]
    have hc (x : X n) : check A x = bit (A i x) := by
      rw [check_eq, Fintype.sum_eq_single 0 (fun u hu => (hu (he u)).elim)]
      have ho : check (low A) x = false := by unfold check; rw [he (∑ v, low A v x • v)]; simp
      rw [ho, Bool.false_or]
    rw [funext hl, funext hc, Set.insert_eq_of_mem (Set.mem_singleton_self _)]
    exact Synthesis.of_mem (ha i hi)
  | succ r hr ih =>
    have hhi (u : G r) := ha (cons 1 u) (by simp [cons_zero])
    have hh := parity (fun u => A (cons 1 u)) hhi univ univ_nonempty
    let high := fun x => bit (∑ u, A (cons 1 u) x)
    let W := {u : G r // u ≠ 0}
    let w := fun i : W => fun x => bit (low A i.val x)
    have hw (u : W) : Synthesis B s {w u} 1 := by
      simp only [w, low, u.property]
      exact plus (ha (cons 0 u.val) (by simp [cons_zero, u.property])) (hhi u.val)
    have hl := Synthesis.family w (fun _ => 1) hw
    have card : Fintype.card (G r) = 2 ^ r := by simp [G, F, ZMod.card]
    have cw : Fintype.card W = 2 ^ r - 1 := by
      unfold W
      rw [Fintype.card_subtype_compl (fun x : G r => x = 0)]
      simp [card]
    have hp : Synthesis B s (Set.range w ∪ {high}) (2 ^ r - 1 + (2 ^ r - 1)) := by
      simpa only [sum_const, card_univ, cw, card, smul_eq_mul, mul_one, high] using hl.union hh
    let S := s ∪ (Set.range w ∪ {high})
    have hrec : Synthesis B S {total (low A), check (low A)} (2 * (2 ^ r - 1) - 2) :=
      ih (low A) (by simp [low]) (fun u hu => Or.inr (Or.inl ⟨⟨u, hu⟩, rfl⟩))
    let U := S ∪ {total (low A), check (low A)}
    have ht : Synthesis B U {total A} 1 := by
      rw [funext (total_eq A hz)]
      have h1 : total (low A) ∈ U := Or.inr (Or.inl rfl)
      have h2 : (fun x => bit (A (cons 1 0) x)) ∈ U := Or.inl (Or.inl (hhi 0))
      exact plus (f := fun x => ∑ u, low A u x) h1 h2
    have hc : Synthesis B U {check A} 1 := by
      rw [funext (check_eq A)]
      exact bin (· || ·) (Or.inr (Or.inr rfl)) (Or.inl (Or.inr (Or.inr rfl)))
    refine (hp.trans (hrec.trans (ht.union hc))).mono .rfl ?_ ?_
    · intro x hx
      simpa only [Set.mem_insert_iff, Set.mem_union, Set.mem_singleton_iff] using hx
    have : 2 ≤ (2 : ℕ) ^ r := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr
    rw [pow_succ]; omega

/-- For the nonzero binary columns, parity AND nonzero syndrome costs at most
2N − 1 full binary gates where N = 2 ^ r − 1. -/
private theorem upper (A : G r → X n → F) (hr : 1 ≤ r) (hz : ∀ x, A 0 x = 0)
    (ha : ∀ u ≠ 0, (fun x => bit (A u x)) ∈ inputs n) :
    complexity B (single fun x => total A x && check A x) ≤ 2 * (2 ^ r - 1) - 1 := by
  have h := pair A hr hz ha
  have had : Synthesis B (inputs n ∪ {total A, check A}) {fun x => total A x && check A x} 1 :=
    bin (· && ·) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
  have : 2 ≤ (2 : ℕ) ^ r := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hr
  exact (h.trans had).complexity_le.trans (by omega)


private def signals (e : Fin n ≃ {u : G r // u ≠ 0}) (u : G r) (x : X n) : F :=
  if hu : u ≠ 0 then (if x (e.symm ⟨u, hu⟩) then 1 else 0) else 0

private theorem on_set (e : Fin n ≃ {u : G r // u ≠ 0}) (s : Finset (Fin n))
    {M : Type} [AddCommMonoid M] [Module F M] (g : G r → M) :
    (∑ v, signals e v (bits s) • g v) = ∑ i ∈ s, g (e i).val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun u : G r => u ≠ 0)]
  have he : (∑ v : {u : G r // ¬u ≠ 0}, signals e v.val (bits s) • g v.val) = 0 :=
    sum_eq_zero fun v _ => by simp [signals, not_not.mp v.property]
  rw [he, add_zero, ← e.sum_comp]
  have hs : ∀ i : Fin n, signals e (e i).val (bits s) =
      (if i ∈ s then 1 else 0) := fun i => by
    simp [signals, (e i).property, bits]
  simp only [hs, ite_smul, one_smul, zero_smul, ← sum_filter]
  simp

/-- Circuit fitting every triple whose column sum vanishes. -/
theorem fit_cover {T : Finset (Finset (Fin n))} (hn : n = 2 ^ r - 1) (hl : 2 ≤ n)
    (hT : Cover T) (e : Fin n ≃ {x : G r // x ≠ 0})
    (hs : ∀ t ∈ T, ∑ i ∈ t, (e i).val = 0) :
    ∃ C : Circuit (fullSignature 2 Bool) n 1, C.size ≤ 2 * n - 1 ∧
      ∀ x ∈ (sample T).image bits, C.eval fullInterpretation x 0 = unitLayer n x := by
  have hr : 1 ≤ r := by
    by_contra! h
    rw [show r = 0 by omega] at hn
    simp at hn
    omega
  have hb := upper (n := n) (signals e) hr (by simp [signals]) (by
    intro u hu
    refine ⟨e.symm ⟨u, hu⟩, ?_⟩
    funext x
    simp [signals, hu, bit])
  obtain ⟨C, hC, he⟩ := exists_computes_size_eq_complexity
    (I := B) (f := single fun x => total (signals e) x && check (signals e) x)
  refine ⟨C, he.le.trans (by rwa [← hn] at hb), ?_⟩
  intro x hx
  obtain ⟨s, hD, rfl⟩ := mem_image.mp hx
  rw [congrFun (hC _) 0, unit_on]
  have ht := on_set e s (fun _ => (1 : F))
  simp only [smul_eq_mul, mul_one] at ht
  have hv := on_set e s id
  change (bit _ && decide ((∑ v, signals e v (bits s) • v) ≠ (0 : G r))) = _
  simp only [id_eq] at hv
  rw [ht, hv]
  rcases mem_sample.mp hD with h | h
  · interval_cases j : s.card
    · simp [card_eq_zero.mp j, bit]
    · obtain ⟨i, rfl⟩ := card_eq_one.mp j
      simp [bit, (e i).property]
    · have hzero : ∑ _i ∈ s, (1 : F) = 0 := by
        rw [sum_const, j]; decide
      simp [hzero, bit]
  · simp [hs s h, hT.1 s h]

end Syndrome

open Syndrome

variable {n : ℕ}

/-- On the nonzero binary columns the unit layer has a minimum-size pair certificate.
Every fitting circuit needs at least 2n − 2 gates, and one uses at most 2n − 1 gates on
the same sample. No promise is made on unconstrained inputs. -/
public theorem tight (r : ℕ) (hn : n = 2 ^ r - 1) (hl : 2 ≤ n) :
    ∃ D : Finset (Finset (Fin n)), Certificate D (unitLayer n) ∧
      3 * (D.image bits).card = 3 * (1 + n) + 4 * n.choose 2 ∧
      Cslib.MCSP.SharpMagnification.IsB2Obstruction (2 * n - 3)
        (D.image bits) (unitLayer n) ∧
      ∃ C : Circuit (fullSignature 2 Bool) n 1, C.size ≤ 2 * n - 1 ∧
        ∀ x ∈ D.image bits, C.eval fullInterpretation x 0 = unitLayer n x := by
  obtain ⟨T, hT, hc, e, hs⟩ := steiner r hn
  refine ⟨sample T, certificate_of_cover hT, ?_,
    obstruction hl (certificate_of_cover hT), fit_cover hn hl hT e hs⟩
  rw [card_image_of_injective _ bits_inj, sample_size hT, Fintype.card_fin]
  omega

end Cslib.MCSP.SharpMagnification.PairTest
