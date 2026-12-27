/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Foundations.Data.Code.Basic
public import Mathlib.Data.Rat.Defs
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.Code.HammingBound
import CslibFrontier.Foundations.Data.Code.HammingCode
import CslibFrontier.Foundations.Data.Hamming

/-!
# The binary hat-guessing game

Each player sees every hat except their own. The team wins if somebody guesses
and no guess is wrong. The graph of a strategy directs a one-bit edge from an
incorrect guess to the world where that guess is correct. The winning worlds
are exactly the vertices with incoming edges and no outgoing edges.

## Main results

* `Cslib.HatGuessing.exists_half_le_probability`: the fixed-player strategy.
* `Cslib.HatGuessing.exists_strategy_iff_exists_graph`: the graph characterization.
* `Cslib.HatGuessing.probability_le`: at most `n / (n + 1)` for `n` players.
* `Cslib.HatGuessing.exists_probability_eq_of_hamming_length`: the bound is attained at
  Hamming lengths.

These are the four parts of [GuruswamiRudraSudan2025, Exercise 1.18, pp. 25–26].
-/

public section

namespace Cslib.HatGuessing

open BitString Finset Function

/-- A coordinated pure strategy. Player `i` sees the hats outside `i` and returns
their guess or `none` to abstain. -/
abbrev Strategy (ι : Type*) := ∀ i : ι, ({j : ι // j ≠ i} → Bool) → Option Bool

/-- A team wins if at least one player guesses correctly and no player guesses incorrectly. -/
@[expose] def Wins {ι : Type*} (S : Strategy ι) (x : ι → Bool) : Prop :=
  (∃ i, S i (fun j => x j.val) = some (x i)) ∧
    ∀ i b, S i (fun j => x j.val) = some b → b = x i

/-- A vertex with some incoming edge and no outgoing edges. -/
@[expose] def WinningSink {ι : Type*} (G : (ι → Bool) → (ι → Bool) → Prop) (x : ι → Bool) : Prop :=
  (∃ z, G z x) ∧ ∀ z, ¬G x z

variable {ι : Type*} [Fintype ι]

/-- In [GuruswamiRudraSudan2025, Exercise 1.18(2)], hypercube edges join worlds
at distance at most one. This convention permits loops. -/
@[expose] def IsHypercubeDigraph (G : (ι → Bool) → (ι → Bool) → Prop) : Prop :=
  ∀ ⦃x y⦄, G x y → hammingDist x y ≤ 1

-- A graph of loops is admitted by the exercise's convention, and its vertices cannot win.
private example :
    IsHypercubeDigraph (fun (x y : Fin 1 → Bool) => x = y) ∧
      ¬ WinningSink (fun (x y : Fin 1 → Bool) => x = y) (fun _ => false) := by
  refine ⟨?_, fun hs => hs.2 _ rfl⟩
  intro _ _ h
  simp [h]

/-- The probability of a set of worlds under independent, uniformly random hats. -/
@[expose] noncomputable def probability (P : (ι → Bool) → Prop) : ℚ :=
  open Classical in
  (#{x | P x} : ℚ) / 2 ^ Fintype.card ι

section StrategyGraph

variable [DecidableEq ι]

/-- A directed edge records a player's guess that would be wrong at its source
and correct at its target. -/
@[expose] def strategyGraph (S : Strategy ι) (x y : ι → Bool) : Prop :=
  ∃ i : ι, flipOn {i} x = y ∧ S i (fun j => x j.val) = some (y i)

omit [Fintype ι] in
private theorem observe_flip (i : ι) (x : ι → Bool) :
    (fun j : {j : ι // j ≠ i} => flipOn {i} x j.val) = fun j => x j.val :=
  funext fun j => flipOn_singleton_of_ne j.property x

omit [Fintype ι] in
/-- The winning worlds of a strategy are exactly the winning sinks of its graph. -/
theorem wins_iff_winningSink_strategyGraph (S : Strategy ι) (x : ι → Bool) :
    Wins S x ↔ WinningSink (strategyGraph S) x := by
  constructor
  · rintro ⟨⟨i, hi⟩, hsafe⟩
    refine ⟨⟨flipOn {i} x, i, by simp, ?_⟩, ?_⟩
    · rwa [observe_flip]
    · rintro _ ⟨j, rfl, hj⟩
      exact Bool.not_ne_self (x j) ((flipOn_singleton_self j x).symm.trans (hsafe j _ hj))
  · rintro ⟨⟨z, i, rfl, hi⟩, hsafe⟩
    refine ⟨⟨i, by rwa [observe_flip]⟩, fun j b hj => ?_⟩
    by_contra hne
    apply hsafe _ ⟨j, rfl, ?_⟩
    rw [flipOn_singleton_self, ← Bool.eq_not_of_ne hne]
    exact hj

/-- Edges of a strategy graph have Hamming distance one. -/
theorem isHypercubeDigraph_strategyGraph (S : Strategy ι) :
    IsHypercubeDigraph (strategyGraph S) := by
  rintro x _ ⟨i, rfl, _⟩
  exact (hammingDist_flip_self x i).le

/-- Fill the unseen hat with the given candidate bit. -/
private def complete (i : ι) (v : {j : ι // j ≠ i} → Bool) (b : Bool) (j : ι) : Bool :=
  if h : j = i then b else v ⟨j, h⟩

omit [Fintype ι] in
private theorem complete_observe (i : ι) (x : ι → Bool) :
    complete i (fun j => x j.val) (x i) = x := by
  funext j
  by_cases h : j = i <;> simp [complete, h]

omit [Fintype ι] in
private theorem complete_observe_not (i : ι) (x : ι → Bool) :
    complete i (fun j => x j.val) (!x i) = flipOn {i} x := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [complete]
  · simp [complete, h, flipOn_singleton_of_ne h]

/-- A player guesses a bit if the corresponding completion is a winning sink
and the other completion points to it. Both completions are computed from the
player's observation alone. -/
noncomputable def strategyFromGraph (G : (ι → Bool) → (ι → Bool) → Prop) : Strategy ι :=
  open Classical in
  fun i v => if h : ∃ b, WinningSink G (complete i v b) ∧
      G (complete i v (!b)) (complete i v b) then some h.choose else none

omit [Fintype ι] in
private theorem strategyFromGraph_eq_some_iff (G : (ι → Bool) → (ι → Bool) → Prop)
    (i : ι) (v : {j : ι // j ≠ i} → Bool) (b : Bool) :
    strategyFromGraph G i v = some b ↔
      WinningSink G (complete i v b) ∧ G (complete i v (!b)) (complete i v b) := by
  classical
  unfold strategyFromGraph
  split
  next h =>
    constructor
    · intro hb
      exact Option.some.inj hb ▸ h.choose_spec
    · intro hb
      congr 1
      by_contra hne
      have he : h.choose = !b := Bool.eq_not_of_ne hne
      exact (he ▸ h.choose_spec).1.2 (complete i v b) hb.2
  next h =>
    constructor
    · intro hb
      contradiction
    · intro hb
      exact (h ⟨b, hb⟩).elim

/-- Every directed subgraph gives a strategy with exactly its winning sinks as winning worlds. -/
theorem wins_strategyFromGraph_iff {G : (ι → Bool) → (ι → Bool) → Prop}
    (hG : IsHypercubeDigraph G) (x : ι → Bool) :
    Wins (strategyFromGraph G) x ↔ WinningSink G x := by
  constructor
  · rintro ⟨⟨i, hi⟩, _⟩
    exact complete_observe i x ▸ ((strategyFromGraph_eq_some_iff G i _ _).mp hi).1
  · intro hx
    obtain ⟨z, hz⟩ := hx.1
    have hne : x ≠ z := fun he => hx.2 z (he.symm ▸ hz)
    obtain ⟨i, hi, _⟩ := hammingDist_eq_one_iff.mp (show hammingDist x z = 1 by
      have hle := hG hz
      rw [hammingDist_comm] at hle
      have hpos := hammingDist_pos.mpr hne
      omega)
    have hflip : flipOn {i} x = z := by
      rw [flipOn_singleton]
      exact update_not_eq_of_hammingDist_le_one (by rw [hammingDist_comm]; exact hG hz) hi
    refine ⟨⟨i, ?_⟩, ?_⟩
    · apply (strategyFromGraph_eq_some_iff G i _ _).mpr
      simpa only [complete_observe, complete_observe_not, hflip] using And.intro hx hz
    · intro j b hb
      by_contra h
      rw [Bool.eq_not_of_ne h] at hb
      have he := (strategyFromGraph_eq_some_iff G j _ _).mp hb
      rw [complete_observe_not] at he
      have hn : (!(!x j)) = x j := Bool.not_not _
      exact hx.2 _ (by simpa only [hn, complete_observe] using he.2)

end StrategyGraph

/-- The achievable winning probabilities in the game are exactly the winning-sink
probabilities of directed subgraphs of the hypercube. This gives equality of their
optima [GuruswamiRudraSudan2025, Exercise 1.18(2)]. -/
theorem exists_strategy_iff_exists_graph (p : ℚ) :
    (∃ S : Strategy ι, probability (Wins S) = p) ↔
      ∃ G : (ι → Bool) → (ι → Bool) → Prop, IsHypercubeDigraph G ∧
        probability (WinningSink G) = p := by
  classical
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨strategyGraph S, isHypercubeDigraph_strategyGraph S,
      (congrArg probability (funext fun x =>
        propext (wins_iff_winningSink_strategyGraph S x).symm)).trans hS⟩
  · rintro ⟨G, hG, hp⟩
    exact ⟨strategyFromGraph G, (congrArg probability
      (funext fun x => propext (wins_strategyFromGraph_iff hG x))).trans hp⟩

/-- A fixed player guessing zero achieves probability one half
[GuruswamiRudraSudan2025, Exercise 1.18(1)]. -/
theorem exists_half_le_probability [Nonempty ι] :
    ∃ S : Strategy ι, (1 : ℚ) / 2 ≤ probability (Wins S) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  let S : Strategy ι := fun j _ => if j = i then some false else none
  have hwin : Wins S = fun x => x i = false := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨j, hj⟩, _⟩
      by_cases h : j = i
      · subst j
        exact (Option.some.inj (by simpa only [S, ite_true] using hj)).symm
      · simp [S, h] at hj
    · intro hx
      refine ⟨⟨i, by simp [S, hx]⟩, fun j b h => ?_⟩
      by_cases hj : j = i
      · subst j
        exact (Option.some.inj (by simpa only [S, ite_true] using h)).symm.trans hx.symm
      · simp [S, hj] at h
  refine ⟨S, ?_⟩
  rw [hwin, probability]
  simp_rw [← parityOn_singleton i]
  rw [card_filter_parityOn_eq (singleton_nonempty i)]
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have he : (2 : ℚ) ^ (Fintype.card ι - 1) * 2 = 2 ^ Fintype.card ι := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [Nat.cast_pow, Nat.cast_ofNat, ← he]
  exact le_of_eq (by field_simp)

open scoped BigOperators in
private theorem card_winningSink_le {G : (ι → Bool) → (ι → Bool) → Prop}
    (hG : IsHypercubeDigraph G) :
    open Classical in
    #{x | WinningSink G x} ≤ Fintype.card ι * #{x | ¬WinningSink G x} := by
  classical
  let L : Finset (ι → Bool) := univ.filter fun x => ¬WinningSink G x
  let N (x : ι → Bool) : Finset (ι → Bool) := univ.image fun i : ι => flipOn {i} x
  have hcov : ({x | WinningSink G x} : Finset (ι → Bool)) ⊆ L.biUnion N := by
    intro x hx
    have hwin := (mem_filter.mp hx).2
    obtain ⟨z, hz⟩ := hwin.1
    have hne : z ≠ x := fun h => hwin.2 x (h ▸ hz)
    have hdist : hammingDist z x = 1 := by
      have hp := hammingDist_pos.mpr hne
      have hle := hG hz
      omega
    obtain ⟨i, hi, _⟩ := hammingDist_eq_one_iff.mp hdist
    have he : flipOn {i} z = x := by
      rw [flipOn_singleton]
      exact update_not_eq_of_hammingDist_le_one (hG hz) hi
    exact mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, fun h => h.2 x hz⟩,
      mem_image.mpr ⟨i, mem_univ _, he⟩⟩
  calc
    _ ≤ #(L.biUnion N) := card_le_card hcov
    _ ≤ ∑ z ∈ L, #(N z) := card_biUnion_le
    _ ≤ ∑ _z ∈ L, Fintype.card ι := sum_le_sum fun _ _ => card_image_le.trans_eq card_univ
    _ = Fintype.card ι * #L := by simp [mul_comm]

/-- The winning-sink probability is at most `n / (n + 1)`
[GuruswamiRudraSudan2025, Exercise 1.18(3)]. -/
theorem probability_winningSink_le {G : (ι → Bool) → (ι → Bool) → Prop}
    (hG : IsHypercubeDigraph G) :
    probability (WinningSink G) ≤ (Fintype.card ι : ℚ) / (Fintype.card ι + 1) := by
  classical
  let n := Fintype.card ι
  let W : Finset (ι → Bool) := univ.filter fun x => WinningSink G x
  have hcompl : Wᶜ = univ.filter fun x => ¬WinningSink G x := by ext x; simp [W]
  have hcard : #W + #(Wᶜ) = 2 ^ n := by
    rw [card_add_card_compl, Fintype.card_fun, Fintype.card_bool]
  have h := card_winningSink_le hG
  change #W ≤ n * _ at h
  rw [← hcompl] at h
  change (#W : ℚ) / 2 ^ n ≤ (n : ℚ) / (n + 1)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  exact_mod_cast (show #W * (n + 1) ≤ n * 2 ^ n by
    rw [← hcard, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_comm #W n]
    exact Nat.add_le_add_left h _)

/-- No strategy exceeds the hypercube counting bound. -/
theorem probability_le (S : Strategy ι) :
    probability (Wins S) ≤ (Fintype.card ι : ℚ) / (Fintype.card ι + 1) := by
  obtain ⟨G, hG, heq⟩ := (exists_strategy_iff_exists_graph _).mp ⟨S, rfl⟩
  exact heq ▸ probability_winningSink_le hG

/-- Hamming codes attain the optimal hat-guessing probability at lengths `2^m - 1`
[GuruswamiRudraSudan2025, Exercise 1.18(4)]. -/
theorem exists_probability_eq_of_hamming_length {n m : ℕ} (hn : n + 1 = 2 ^ m) :
    ∃ S : Strategy (Fin n), probability (Wins S) = (n : ℚ) / (n + 1) := by
  classical
  let H := Code.parityCheckCode (Code.hammingCheckMatrix n)
  let C : Finset (Fin n → Bool) := univ.filter fun x => x ∈ H
  let G (x y : Fin n → Bool) := x ∈ C ∧ hammingDist x y = 1
  have hG : IsHypercubeDigraph G := fun _ _ h => h.2.le
  have hset : (C : Set (Fin n → Bool)) = H := by ext x; simp [C]
  have hsep : 2 * ((1 : ℕ) : ℕ∞) < Code.minDist (C : Set (Fin n → Bool)) := by
    rw [hset]
    exact (by decide : 2 * ((1 : ℕ) : ℕ∞) < 3).trans_le
      (Code.three_le_minDist_hammingParityCheckCode n)
  have hcover (x : Fin n → Bool) : ∃ z ∈ C, hammingDist z x ≤ 1 := by
    obtain ⟨z, hz, hdist⟩ := Code.exists_hammingDist_le_one_hammingParityCheckCode hn x
    exact ⟨z, mem_coe.mp (hset.symm ▸ hz), hdist⟩
  have hsink : WinningSink G = fun x => x ∉ C := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨z, hz, hdist⟩, hout⟩ hxc
      exact hout z ⟨hxc, (hammingDist_comm x z).trans hdist⟩
    · intro hxc
      obtain ⟨z, hzc, hdist⟩ := hcover x
      have hp := hammingDist_pos.mpr (fun h => hxc (h ▸ hzc) : z ≠ x)
      exact ⟨⟨z, hzc, by omega⟩, fun _ h => hxc h.1⟩
  apply (exists_strategy_iff_exists_graph _).mpr
  refine ⟨G, hG, ?_⟩
  have hpack := (Code.card_mul_card_filter_hammingDist_le_eq_prod_iff hsep (fun _ => false)).mpr
    hcover
  rw [Code.card_filter_hammingDist_le_one (q := 2) (fun _ => rfl)] at hpack
  have hpack' : #C * (n + 1) = 2 ^ n := by simpa [Finset.prod_const] using hpack
  have hcard : #C + #(Cᶜ) = 2 ^ n := by
    rw [card_add_card_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hprob : probability (fun x => x ∉ C) = (#(Cᶜ) : ℚ) / 2 ^ n := by
    rw [probability, Fintype.card_fin]
    congr 3
    ext x
    simp
  rw [hsink, hprob]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  have he : #(Cᶜ) = 2 ^ n - #C := by omega
  exact_mod_cast (show #(Cᶜ) * (n + 1) = n * 2 ^ n by
    rw [he, Nat.sub_mul, hpack', Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_right,
      Nat.mul_comm])

end Cslib.HatGuessing
