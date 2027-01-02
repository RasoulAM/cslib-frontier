/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Randomized
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Public-coin randomized communication complexity of equality (`R^{pub}_{1/3}(EQ) = 2`)

Constructs the `(k + 1)`-bit one-sided public-coin equality hash protocol `eqHashPublicCoin`
(error `1 / 2 ^ k`, [KushilevitzNisan1997, Example 3.13]) and the `2`-bit two-sided protocol
`eqTwoBitPublicCoin` (error `1 / 3`), and proves via Yao's averaging lemma that every public-coin
protocol for `equality` on a type with at least two elements needs at least `2` bits for every
error `ε < 1 / 2`, giving the exact value `R^{pub}_{1/3}(EQ) = 2`.

## Main definitions

* `Cslib.Communication.eqHashProtocol`, `Cslib.Communication.eqHashPublicCoin`: `(k + 1)`-bit
  public-coin equality protocol with one-sided error `1 / 2 ^ k`.
* `Cslib.Communication.eqTwoBitPublicCoin`: `2`-bit public-coin equality protocol with two-sided
  error `1 / 3`.

## Main results

* `Cslib.Communication.eqHashPublicCoin_errorProb_self`: zero error of `eqHashPublicCoin` on equal
  inputs (one-sided completeness).
* `Cslib.Communication.PublicCoin.ecomplexityFun_equality_two_pow_le`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_equality_one_third_le`,
  `Cslib.Communication.PublicCoin.two_le_ecomplexityFun_equality`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_equality_one_third`: public-coin bounds and exact
  value `R^{pub}_{1/3}(EQ) = 2`.

## References

* [E. Kushilevitz and N. Nisan, *Communication Complexity*, Chapter 3, Example 3.13]
  [KushilevitzNisan1997]
-/

public section

namespace Cslib.Communication

open Finset Probability

section PublicCoinEquality

variable {X : Type*}

/-- Deterministic `(k + 1)`-bit equality test parameterized by `k` hash functions `h`: Alice sends
`fun i => h i x` and Bob announces whether `h i x = h i y` for every `i : Fin k`. -/
@[expose] def eqHashProtocol {k : ℕ} (h : Fin k → X → Bool) : Protocol X X Bool :=
  Protocol.aliceSend k (fun x i => h i x) fun m =>
    Protocol.bob (fun y => decide (∀ i, m i = h i y)) (.output false) (.output true)

@[simp] theorem run_eqHashProtocol {k : ℕ} (h : Fin k → X → Bool) (x y : X) :
    (eqHashProtocol h).run x y = decide (∀ i, h i x = h i y) := by
  dsimp only [eqHashProtocol]
  rw [Protocol.run_aliceSend, Protocol.run_bob]
  cases decide (∀ i, h i x = h i y) <;> rfl

theorem depth_eqHashProtocol_le {k : ℕ} (h : Fin k → X → Bool) :
    (eqHashProtocol h).depth ≤ k + 1 :=
  Protocol.depth_aliceSend_le fun _ => by simp

/-- Public-coin `(k + 1)`-bit equality protocol drawing `k` independent uniform random functions
`X → Bool`. -/
noncomputable def eqHashPublicCoin (X : Type*) [Fintype X] [DecidableEq X] (k : ℕ) :
    PublicCoin X X Bool :=
  (PMF.uniformOfFintype (Fin k → X → Bool)).map eqHashProtocol

/-- Public-coin `2`-bit equality protocol with two-sided error `1 / 3`: outputs `false` with
probability `1 / 3` (`t = 0`, depth `0`) and runs the 1-bit hash test with probability `2 / 3`
(`t ≠ 0`, depth `2`). -/
noncomputable def eqTwoBitPublicCoin (X : Type*) [Fintype X] [DecidableEq X] :
    PublicCoin X X Bool :=
  (PMF.uniformOfFintype (Fin 3 × (X → Bool))).map fun p =>
    if p.1 = 0 then Protocol.output false else eqHashProtocol (k := 1) (fun _ => p.2)

private theorem two_mul_card_hash_eq [Fintype X] [DecidableEq X] {x y : X} (hxy : x ≠ y) :
    2 * #{h : X → Bool | h x = h y} = Fintype.card (X → Bool) := by
  let flip : (X → Bool) → (X → Bool) := fun h => Function.update h x (!h x)
  have hinv : Function.Involutive flip := fun h => by
    funext z
    by_cases hz : z = x
    · subst hz; simp [flip]
    · simp [flip, hz]
  have hbij : #{h : X → Bool | h x = h y} = #{h : X → Bool | ¬h x = h y} := by
    refine Finset.card_bij (fun h _ => flip h) (fun h hh => ?_)
      (fun h₁ _ h₂ _ heq => hinv.injective heq) (fun h hh => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hh ⊢
      simp only [flip, Function.update_self, Function.update_of_ne hxy.symm, hh,
        Bool.not_eq_self, not_false_eq_true]
    · refine ⟨flip h, ?_, hinv h⟩
      simp only [mem_filter, mem_univ, true_and] at hh ⊢
      simp only [flip, Function.update_self, Function.update_of_ne hxy.symm]
      cases hx : h x <;> cases hy : h y <;> simp_all
  have hsum := card_filter_add_card_filter_not (s := (univ : Finset (X → Bool)))
    (fun h => h x = h y)
  simp only [card_univ] at hsum
  omega

private theorem two_pow_mul_card_hash_pi_eq [Fintype X] [DecidableEq X] (k : ℕ) {x y : X}
    (hxy : x ≠ y) :
    2 ^ k * #{h : Fin k → X → Bool | ∀ i, h i x = h i y} = Fintype.card (Fin k → X → Bool) := by
  set S : Finset (X → Bool) := univ.filter fun h => h x = h y
  have hpi : #{h : Fin k → X → Bool | ∀ i, h i x = h i y} = #S ^ k := by
    have hset : (univ.filter fun h : Fin k → X → Bool => ∀ i, h i x = h i y) =
        Fintype.piFinset fun _ : Fin k => S := by
      ext h
      simp [S]
    rw [hset, Fintype.card_piFinset_const]
  rw [hpi, ← mul_pow, two_mul_card_hash_eq hxy]
  have hcard : Fintype.card (Fin k → X → Bool) = Fintype.card (X → Bool) ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
  exact hcard.symm

theorem eqHashPublicCoin_depth_le [Fintype X] [DecidableEq X] (k : ℕ) :
    (eqHashPublicCoin X k).depth ≤ k + 1 :=
  PMF.maxCost_map_le_of_le Protocol.depth eqHashProtocol _ fun h _ =>
    Nat.cast_le.2 (depth_eqHashProtocol_le h)

/-- The public-coin equality hash never errs when the inputs are equal. -/
theorem eqHashPublicCoin_errorProb_self [Fintype X] [DecidableEq X] (k : ℕ) (x : X) :
    (eqHashPublicCoin X k).errorProb (fun x y z => equality x y = z) x x = 0 := by
  have hempty : eqHashProtocol ⁻¹' {p : Protocol X X Bool | ¬equality x x = p.run x x} =
      (∅ : Set (Fin k → X → Bool)) := by
    ext h
    simp [equality]
  rw [PublicCoin.errorProb, eqHashPublicCoin, PMF.errorProb, PMF.toOuterMeasure_map_apply]
  rw [hempty]
  simp

theorem eqHashPublicCoin_solves [Fintype X] [DecidableEq X] (k : ℕ) :
    (eqHashPublicCoin X k).Solves (1 / (2 : ℝ) ^ k)
      (fun x y z => equality x y = z) Set.univ Set.univ := by
  classical
  intro x _ y _
  by_cases hxy : x = y
  · subst hxy
    rw [eqHashPublicCoin_errorProb_self]
    positivity
  · rw [PublicCoin.errorProb, eqHashPublicCoin, PMF.errorProb, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hfilt : (univ.filter fun h : Fin k → X → Bool =>
        h ∈ eqHashProtocol ⁻¹' {p : Protocol X X Bool | ¬equality x y = p.run x y}) =
        univ.filter fun h : Fin k → X → Bool => ∀ i, h i x = h i y := by
      ext h; simp [equality, hxy, run_eqHashProtocol]
    rw [hfilt]
    have hcard : (2 : ℝ) ^ k * (#{h : Fin k → X → Bool | ∀ i, h i x = h i y} : ℝ) =
        (Fintype.card (Fin k → X → Bool) : ℝ) := by
      exact_mod_cast two_pow_mul_card_hash_pi_eq k hxy
    have hpos : (0 : ℝ) < Fintype.card (Fin k → X → Bool) := by positivity
    rw [div_le_iff₀ hpos]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    field_simp
    linarith

/-- **Public-coin `(k + 1)`-bit upper bound for `equality`**: for any finite type `X` and
`k : ℕ`, the two-sided public-coin communication complexity `PublicCoin.ecomplexityFun` of
`equality` at error `1 / 2 ^ k` is at most `k + 1`. The witnessing protocol `eqHashPublicCoin X k`
additionally has one-sided error (zero error on equal inputs; see
`eqHashPublicCoin_errorProb_self`). -/
theorem PublicCoin.ecomplexityFun_equality_two_pow_le [Finite X] [DecidableEq X] (k : ℕ) :
    PublicCoin.ecomplexityFun (1 / (2 : ℝ) ^ k) (equality : X → X → Bool) ≤ k + 1 := by
  have := Fintype.ofFinite X
  exact (PublicCoin.ecomplexity_le_depth (eqHashPublicCoin_solves k)).trans
    (eqHashPublicCoin_depth_le k)

theorem eqTwoBitPublicCoin_depth_le [Fintype X] [DecidableEq X] :
    (eqTwoBitPublicCoin X).depth ≤ 2 := by
  refine PMF.maxCost_map_le_of_le Protocol.depth _ _ fun p _ => ?_
  by_cases h0 : p.1 = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    exact Nat.cast_le.2 (depth_eqHashProtocol_le (k := 1) fun _ => p.2)

private theorem eqTwoBitPublicCoin_errorProb [Fintype X] [DecidableEq X] (x y : X) :
    (eqTwoBitPublicCoin X).errorProb (fun x y z => equality x y = z) x y = 1 / 3 := by
  classical
  rw [PublicCoin.errorProb, eqTwoBitPublicCoin, PMF.errorProb, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_prod, Fintype.card_fin]
  set N : ℕ := Fintype.card (X → Bool)
  have hNpos : (0 : ℝ) < N := by
    dsimp only [N]
    positivity
  have hcard : #(univ.filter fun p : Fin 3 × (X → Bool) =>
      p ∈ (fun p : Fin 3 × (X → Bool) =>
        if p.1 = 0 then Protocol.output false else eqHashProtocol (k := 1) fun _ => p.2) ⁻¹'
          {q : Protocol X X Bool | ¬equality x y = q.run x y}) = N := by
    by_cases hxy : x = y
    · subst hxy
      have hset : (univ.filter fun p : Fin 3 × (X → Bool) =>
          p ∈ (fun p : Fin 3 × (X → Bool) =>
            if p.1 = 0 then Protocol.output false else eqHashProtocol (k := 1) fun _ => p.2) ⁻¹'
              {q : Protocol X X Bool | ¬equality x x = q.run x x}) =
          ({0} : Finset (Fin 3)) ×ˢ (univ : Finset (X → Bool)) := by
        ext ⟨t, h⟩
        fin_cases t <;> simp [equality]
      rw [hset, card_product, card_singleton, card_univ, one_mul]
    · have hset : (univ.filter fun p : Fin 3 × (X → Bool) =>
          p ∈ (fun p : Fin 3 × (X → Bool) =>
            if p.1 = 0 then Protocol.output false else eqHashProtocol (k := 1) fun _ => p.2) ⁻¹'
              {q : Protocol X X Bool | ¬equality x y = q.run x y}) =
          ({1, 2} : Finset (Fin 3)) ×ˢ (univ.filter fun h : X → Bool => h x = h y) := by
        ext ⟨t, h⟩
        fin_cases t <;> simp [equality, hxy]
      rw [hset, card_product, card_pair (by decide)]
      exact two_mul_card_hash_eq hxy
  rw [hcard]
  push_cast
  field_simp

theorem eqTwoBitPublicCoin_solves [Fintype X] [DecidableEq X] :
    (eqTwoBitPublicCoin X).Solves (1 / 3)
      (fun x y z => equality x y = z) Set.univ Set.univ := fun x _ y _ =>
  (eqTwoBitPublicCoin_errorProb x y).le

/-- **Public-coin `2`-bit upper bound at error `1 / 3`**: `R^{pub}_{1/3}(EQ) ≤ 2` on every finite
type `X`. -/
theorem PublicCoin.ecomplexityFun_equality_one_third_le [Finite X] [DecidableEq X] :
    PublicCoin.ecomplexityFun (1 / 3) (equality : X → X → Bool) ≤ 2 := by
  have := Fintype.ofFinite X
  exact (PublicCoin.ecomplexity_le_depth (eqTwoBitPublicCoin_solves (X := X))).trans
    (eqTwoBitPublicCoin_depth_le (X := X))

private theorem depth_le_one_eq_const_left_or_right {Y Z : Type*} (p : Protocol X Y Z)
    (hd : p.depth ≤ 1) :
    (∀ x y₁ y₂, p.run x y₁ = p.run x y₂) ∨ (∀ x₁ x₂ y, p.run x₁ y = p.run x₂ y) := by
  match p with
  | .output _ => exact Or.inl fun _ _ _ => rfl
  | .alice _ (.output _) (.output _) => exact Or.inl fun _ _ _ => by simp
  | .bob _ (.output _) (.output _) => exact Or.inr fun _ _ _ => by simp
  | .alice _ (.alice ..) _ | .alice _ (.bob ..) _ | .alice _ _ (.alice ..) | .alice _ _ (.bob ..)
  | .bob _ (.alice ..) _ | .bob _ (.bob ..) _ | .bob _ _ (.alice ..) | .bob _ _ (.bob ..) =>
    simp at hd

private theorem two_le_card_err_of_ignore_second [DecidableEq X] {a b : X} (hab : a ≠ b)
    (g : X → X → Bool) (hconst : ∀ x y₁ y₂, g x y₁ = g x y₂) :
    let fpair : Bool × Bool → X × X := fun q => (if q.1 then a else b, if q.2 then a else b)
    2 ≤ #{q : Bool × Bool | ¬equality (fpair q).1 (fpair q).2 = g (fpair q).1 (fpair q).2} := by
  intro fpair
  set S : Finset (Bool × Bool) := univ.filter fun q : Bool × Bool =>
    ¬equality (fpair q).1 (fpair q).2 = g (fpair q).1 (fpair q).2
  have h1 := hconst a a b
  have h2 := hconst b a b
  have hmem1 : (true, true) ∈ S ∨ (true, false) ∈ S := by
    by_cases ha : g a a = true
    · right
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      dsimp only [fpair]
      simp only [↓reduceIte, Bool.false_eq_true, ← h1, ha, equality, hab, decide_false,
        not_false_eq_true]
    · left
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      dsimp only [fpair]
      simp only [↓reduceIte, equality, decide_true, Bool.true_eq]
      exact ha
  have hmem2 : (false, false) ∈ S ∨ (false, true) ∈ S := by
    by_cases hb : g b b = true
    · right
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      dsimp only [fpair]
      simp only [↓reduceIte, Bool.false_eq_true, h2, hb, equality, hab.symm, decide_false,
        not_false_eq_true]
    · left
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      dsimp only [fpair]
      simp only [Bool.false_eq_true, ↓reduceIte, equality, decide_true, Bool.true_eq]
      exact hb
  rcases hmem1 with h1' | h1' <;> rcases hmem2 with h2' | h2' <;>
    exact (card_pair (by decide)).symm.trans_le
      (card_le_card (insert_subset h1' (singleton_subset_iff.2 h2')))

/-- **Public-coin lower bound for `equality`**: for any finite type `X` with at least two elements
and any error `ε < 1 / 2`, every public-coin protocol computing `equality` needs at least `2`
bits. -/
theorem PublicCoin.two_le_ecomplexityFun_equality [Fintype X] [DecidableEq X]
    (hX : 1 < Fintype.card X) {ε : ℝ} (hε : ε < 1 / 2) :
    2 ≤ PublicCoin.ecomplexityFun ε (equality : X → X → Bool) := by
  classical
  rw [PublicCoin.ecomplexityFun, PublicCoin.le_ecomplexity_iff]
  intro μ hμ
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp hX
  let fpair : Bool × Bool → X × X := fun q => (if q.1 then a else b, if q.2 then a else b)
  let ν : PMF (X × X) := (PMF.uniformOfFintype (Bool × Bool)).map fpair
  obtain ⟨p, hp_supp, hp_err⟩ :=
    hμ.exists_distributionalError_le ν fun _ _ => ⟨trivial, trivial⟩
  suffices h2 : 2 ≤ p.depth from (Nat.cast_le.2 h2).trans (PublicCoin.depth_le_depth hp_supp)
  by_contra hlt
  have hd : p.depth ≤ 1 := by omega
  have herr_ge : (1 / 2 : ℝ) ≤ p.distributionalError ν (fun x y z => equality x y = z) := by
    rw [Protocol.distributionalError, PMF.errorProb, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_prod, Fintype.card_bool]
    set S : Finset (Bool × Bool) := univ.filter fun q : Bool × Bool =>
      ¬equality (fpair q).1 (fpair q).2 = p.run (fpair q).1 (fpair q).2
    have hcount : 2 ≤ #S := by
      rcases depth_le_one_eq_const_left_or_right p hd with hL | hR
      · exact two_le_card_err_of_ignore_second hab p.run hL
      · have hswap := two_le_card_err_of_ignore_second hab (fun x y => p.run y x)
          (fun x y₁ y₂ => hR y₁ y₂ x)
        have hbij : #{q : Bool × Bool |
              ¬equality (fpair q).1 (fpair q).2 = p.run (fpair q).2 (fpair q).1} = #S := by
          refine Finset.card_bij (fun q _ => (q.2, q.1)) (fun q hq => ?_)
            (fun q₁ _ q₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun q hq => ⟨(q.2, q.1), ?_, rfl⟩)
          · simp only [S, mem_filter, mem_univ, true_and, fpair] at hq ⊢
            simpa only [equality, eq_comm] using hq
          · simp only [S, mem_filter, mem_univ, true_and, fpair] at hq ⊢
            simpa only [equality, eq_comm] using hq
        exact hbij ▸ hswap
    have hfilt : (univ.filter fun q : Bool × Bool =>
        q ∈ fpair ⁻¹' {xy : X × X | ¬equality xy.1 xy.2 = p.run xy.1 xy.2}) = S := by
      ext q
      simp [S]
    rw [hfilt]
    have hcount' : (2 : ℝ) ≤ #S := Nat.cast_le.2 hcount
    norm_num
    linarith
  linarith

/-- **Exact public-coin communication complexity of `equality` at error `1 / 3`**: for every
finite type `X` with at least two elements, `R^{pub}_{1/3}(EQ) = 2`. -/
theorem PublicCoin.ecomplexityFun_equality_one_third [Fintype X] [DecidableEq X]
    (hX : 1 < Fintype.card X) :
    PublicCoin.ecomplexityFun (1 / 3) (equality : X → X → Bool) = 2 :=
  le_antisymm PublicCoin.ecomplexityFun_equality_one_third_le
    (PublicCoin.two_le_ecomplexityFun_equality hX (by norm_num))

/-- Positive witness: `eqHashPublicCoin Bool 1` has zero error on equal inputs `(true, true)`,
error at most `1 / 2` on unequal inputs `(true, false)`, and depth at most `2`, while
`PublicCoin.ecomplexityFun_equality_two_pow_le` bounds two-sided complexity by `2`. -/
private example :
    (eqHashPublicCoin Bool 1).errorProb (fun x y z => equality x y = z) true true = 0 ∧
    (eqHashPublicCoin Bool 1).errorProb (fun x y z => equality x y = z) true false ≤ 1 / 2 ∧
    (eqHashPublicCoin Bool 1).depth ≤ 2 ∧
    PublicCoin.ecomplexityFun (1 / (2 : ℝ) ^ 1) (equality : Bool → Bool → Bool) ≤ 2 := by
  refine ⟨eqHashPublicCoin_errorProb_self 1 true, ?_, eqHashPublicCoin_depth_le 1,
    PublicCoin.ecomplexityFun_equality_two_pow_le 1⟩
  simpa using eqHashPublicCoin_solves (X := Bool) 1 true trivial false trivial

/-- Negative witness for two-sided vs. one-sided error at `k = 1`: `eqTwoBitPublicCoin Bool`
satisfies `Solves (1 / 2 ^ 1)` with depth `≤ 2` yet errs with probability `1 / 3` on `(true, true)`,
and the 0-bit blind fair coin already achieves `PublicCoin.ecomplexityFun (1 / 2 ^ 1) equality = 0`.
-/
private example :
    (eqTwoBitPublicCoin Bool).errorProb (fun x y z => equality x y = z) true true = 1 / 3 ∧
    (eqTwoBitPublicCoin Bool).Solves (1 / (2 : ℝ) ^ 1)
      (fun x y z => equality x y = z) Set.univ Set.univ ∧
    PublicCoin.ecomplexityFun (1 / (2 : ℝ) ^ 1) (equality : Bool → Bool → Bool) = 0 := by
  classical
  refine ⟨eqTwoBitPublicCoin_errorProb true true,
    (eqTwoBitPublicCoin_solves (X := Bool)).mono (by norm_num) subset_rfl subset_rfl, ?_⟩
  let μ₀ : PublicCoin Bool Bool Bool := (PMF.uniformOfFintype Bool).map Protocol.output
  have hsol : μ₀.Solves (1 / (2 : ℝ) ^ 1) (fun x y z => equality x y = z) Set.univ Set.univ := by
    intro x _ y _
    dsimp only [μ₀]
    rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_map_apply,
      PMF.toOuterMeasure_uniformOfFintype_toReal, Fintype.card_bool]
    have hset : (univ.filter fun b : Bool =>
        b ∈ Protocol.output ⁻¹'
          {p : Protocol Bool Bool Bool | ¬equality x y = p.run x y}) = {!equality x y} := by
      ext b
      cases x <;> cases y <;> cases b <;> simp [equality]
    rw [hset, card_singleton]
    norm_num
  have hd : μ₀.depth ≤ 0 :=
    PMF.maxCost_map_le_of_le Protocol.depth Protocol.output _ fun _ _ => le_rfl
  exact le_antisymm ((PublicCoin.ecomplexity_le_depth hsol).trans hd) zero_le

/-- Negative witness for one-sided depth `≤ 1` on `Bool`: unlike two-sided `ecomplexityFun`, any
depth-`≤ 1` public-coin protocol with zero error on equal inputs errs with probability `1` on
`(true, false)`. -/
private example (μ : PublicCoin Bool Bool Bool) (hdepth : μ.depth ≤ 1)
    (hself : ∀ x, μ.errorProb (fun x y z => equality x y = z) x x = 0) :
    μ.errorProb (fun x y z => equality x y = z) true false = 1 := by
  classical
  have hsupp_run (x : Bool) {p : Protocol Bool Bool Bool} (hp : p ∈ μ.support) :
      p.run x x = true := by
    by_contra hne
    have herr := hself x
    rw [PublicCoin.errorProb, PMF.errorProb] at herr
    let S : Set (Protocol Bool Bool Bool) := {q | ¬equality x x = q.run x x}
    have hmem : p ∈ S := by
      simpa [S, equality] using fun h : true = p.run x x => hne h.symm
    have hle : μ p ≤ μ.toOuterMeasure S := by
      rw [PMF.toOuterMeasure_apply, ← Set.indicator_of_mem hmem μ]
      exact le_tsum _ p
    have htop : μ.toOuterMeasure S ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (by
        rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
        exact tsum_le_tsum fun q => Set.indicator_le_self _ μ q)
    have hpos : (0 : ℝ) < (μ p).toReal :=
      ENNReal.toReal_pos ((PMF.mem_support_iff ..).mp hp) (PMF.apply_ne_top _ _)
    have hto : (μ p).toReal ≤ (μ.toOuterMeasure S).toReal := ENNReal.toReal_mono htop hle
    linarith
  let E : Set (Protocol Bool Bool Bool) := {q | ¬equality true false = q.run true false}
  have htf : ∀ p ∈ μ.support, p ∈ E := by
    intro p hp
    have hp_d : p.depth ≤ 1 := by
      exact_mod_cast (PublicCoin.depth_le_depth hp).trans hdepth
    have hrun : p.run true false = true := by
      rcases depth_le_one_eq_const_left_or_right p hp_d with hL | hR
      · rw [hL true false true, hsupp_run true hp]
      · rw [hR true false false, hsupp_run false hp]
    simp [E, equality, hrun]
  rw [PublicCoin.errorProb, PMF.errorProb, PMF.toOuterMeasure_apply]
  have htsum : ∑' p, E.indicator μ p = 1 := by
    rw [← μ.tsum_coe]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ μ.support
    · exact Set.indicator_of_mem (htf p hp) μ
    · have h0 : μ p = 0 := not_not.mp ((PMF.mem_support_iff ..).not.mp hp)
      simp [Set.indicator, h0]
  rw [htsum, ENNReal.toReal_one]

end PublicCoinEquality

end Cslib.Communication
