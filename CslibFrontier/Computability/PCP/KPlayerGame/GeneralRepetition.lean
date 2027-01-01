/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerGame.PlayerCloning
public import Mathlib.Topology.Basic
import CslibFrontier.Foundations.Combinatorics.Additive.ShelahHalesJewettAndRadoColumns.HalesJewett

/-!
# Exponential Parallel Repetition for All Finite `k`-Player Games

This module completes the proof of the exponential parallel repetition theorem for all finite
`k`-player nonlocal games from the unrefereed ECCC preprint
[Mittal, TR26-372, Theorem 1.1 and Sections 3.1-3.3][Mittal2026] (exposing a proof by Gemini, 2026),
combining the player-cloning and refutability framework of `PlayerCloning.lean` with Shelah's
primitive-recursive Hales-Jewett theorem (`Cslib.Combinatorics.RamseyAdditive.hales_jewett_combLine`
from [Shelah1988] and [HalesJewett1963]):

1. **Composition and iterated grid cloning (`CloningTransform.comp`,
   `CloningTransform.gridTransform`, Lemma 3.6)**: composing cloning transforms lifts agreement
   coordinatewise (`agree_comp_iff`). Iterating a transform `N` times yields a grid of `C^N`
   copies whose agreement relation `∀ j : Fin N, Φ.agree i (u j) (v j)` is characterized by
   single-coordinate axis-line agreement (`agree_gridTransform_iff_axisLine`).
2. **Pair consistency and coordinate extensions (`IsPairConsistent`, `HasNoConsistentWin`,
   `coordExt`, Definitions 3.4 & 3.7, Lemma 3.8)**: a coordinate extension `coordExt Φ N j y`
   preserves question-support membership (`coordExt_mem_support`), and any winning answer on
   `coordExt Φ N j y` pulls back along any combinatorial line active at `j` to a winning answer on
   `y` (`accepts_combLine_of_accepts_coordExt`).
3. **Pair-consistency elimination (`hasNoConsistentWin_drop_pair`, Lemma 3.5)**: cloning
   `N = shelahHJ |B| |A i₀|` coordinate extensions of `y` on the players where every grid
   coordinate sees `(i₀, x₀)` and applying `hales_jewett_combLine` drops `(i₀, x₀)` from the
   consistency set `S`.
4. **Refutability equivalence and exponential decay (`isRefutable_of_value_lt_one`,
   `isRefutable_iff_value_lt_one`, `exists_exp_decay_of_value_lt_one`,
   `tendsto_value_pow_zero_of_value_lt_one`, Proposition 3.3 & Theorem 1.1)**: for every finite
   `k`-player game `G` with `G.value < 1` (including `k = 0`, `k = 1`, and empty answer alphabets),
   `G` is refutable and there exists `c > 0` such that `(G.pow n).value ≤ Real.exp (-c * n)` for
   all `n : ℕ`, hence `(G.pow n).value → 0` as `n → ∞`.

## Main definitions

* `Cslib.PCP.KPlayerGame.CloningTransform.comp`: composition of two player-cloning transforms.
* `Cslib.PCP.KPlayerGame.CloningTransform.gridTransform`: `N`-fold iterated grid cloning transform.
* `Cslib.PCP.KPlayerGame.IsPairConsistent`: answer consistency on a set of player-question pairs.
* `Cslib.PCP.KPlayerGame.HasNoConsistentWin`: non-existence of an `S`-consistent winning answer in
  some cloned game.
* `Cslib.PCP.KPlayerGame.coordExt`: coordinate extension `ext_j(y)` to the `N`-fold grid game.

## Main results

* `Cslib.PCP.KPlayerGame.CloningTransform.agree_gridTransform_iff_axisLine`: axis-line
  characterization of iterated grid cloning agreement (Lemma 3.6).
* `Cslib.PCP.KPlayerGame.coordExt_mem_support`,
  `Cslib.PCP.KPlayerGame.accepts_combLine_of_accepts_coordExt`: coordinate-extension support and
  combinatorial-line winning pullback (Lemma 3.8).
* `Cslib.PCP.KPlayerGame.hasNoConsistentWin_drop_pair`: single-pair consistency dropping via
  Shelah-Hales-Jewett (Lemma 3.5).
* `Cslib.PCP.KPlayerGame.isRefutable_of_value_lt_one`,
  `Cslib.PCP.KPlayerGame.isRefutable_iff_value_lt_one`: every finite game with value `< 1` is
  refutable (Proposition 3.3).
* `Cslib.PCP.KPlayerGame.exists_exp_decay_of_value_lt_one`,
  `Cslib.PCP.KPlayerGame.tendsto_value_pow_zero_of_value_lt_one`: exponential parallel-repetition
  decay and asymptotic vanishing for all finite `k`-player games with value `< 1` (Theorem 1.1).

## References

* [K. Mittal, *Exponential Parallel Repetition for All Multiplayer Games: An Exposition*,
  ECCC TR26-372 (2026), unrefereed preprint exposing a proof by Gemini (2026)][Mittal2026]
* [A. W. Hales and R. I. Jewett, *Regularity and positional games*][HalesJewett1963]
* [S. Shelah, *Primitive recursive bounds for van der Waerden numbers*][Shelah1988]
* Original `cslib-frontier` formalization (`CslibFrontier`, Apache-2.0) by Samuel Schlesinger.
-/

public section

namespace Cslib.PCP.KPlayerGame

section CompAndGrid

variable {P : Type*}

namespace CloningTransform

/-- Copy index type of the composition `base.comp Φ`: nests `Φ`'s copy layers on top of `D`. -/
def compCopy (D : Type) : {C : Type} → CloningTransform P C → Type
  | _, .id => D
  | _, .step Φ _ L _ => Fin L × compCopy D Φ

/-- Equivalence identifying `compCopy D Φ` with the product `C × D`. -/
def compEquiv (D : Type) : {C : Type} → (Φ : CloningTransform P C) → compCopy D Φ ≃ C × D
  | _, .id => (Equiv.punitProd D).symm
  | _, .step Φ _ L _ =>
      (Equiv.prodCongrRight fun _ => compEquiv D Φ).trans (Equiv.prodAssoc (Fin L) _ D).symm

/-- Compose two cloning transforms by applying `Φ`'s steps on top of `base`, lifting each step's
shared-player subset `J ⊆ C × P` to all `base`-copies sharing the same `Φ`-copy and player. -/
def comp {D : Type} (base : CloningTransform P D) :
    {C : Type} → (Φ : CloningTransform P C) → CloningTransform P (compCopy D Φ)
  | _, .id => base
  | _, .step Φ J L hL =>
      (comp base Φ).step { p | ((compEquiv D Φ p.1).1, p.2) ∈ J } L hL

/-- Copy count of a composed cloning transform `base.comp Φ`. -/
@[simp, scoped grind =]
theorem copyCount_comp {D C : Type} (base : CloningTransform P D) (Φ : CloningTransform P C) :
    (base.comp Φ).copyCount = Φ.copyCount * base.copyCount := by
  induction Φ with
  | id =>
    change base.copyCount = (CloningTransform.id (P := P)).copyCount * base.copyCount
    simp
  | step Φ _ L hL ih =>
    change ((base.comp Φ).step _ L hL).copyCount = (Φ.step _ L hL).copyCount * base.copyCount
    simp [ih, mul_assoc]

/-- Agreement in a composed cloning transform `base.comp Φ` holds if and only if both `Φ` and
`base` agree on their respective components under `compEquiv`. -/
@[simp, scoped grind =]
theorem agree_comp_iff {D C : Type} (base : CloningTransform P D) (Φ : CloningTransform P C)
    (i : P) (x y : compCopy D Φ) :
    (base.comp Φ).agree i x y ↔
      Φ.agree i (compEquiv D Φ x).1 (compEquiv D Φ y).1 ∧
        base.agree i (compEquiv D Φ x).2 (compEquiv D Φ y).2 := by
  induction Φ with
  | id =>
    dsimp only [compCopy] at x y
    change base.agree i x y ↔ (CloningTransform.id (P := P)).agree i () () ∧ base.agree i x y
    simp [agree_id]
  | step Φ J L hL ih =>
    dsimp only [compCopy] at x y
    rcases x with ⟨ℓ₁, x'⟩
    rcases y with ⟨ℓ₂, y'⟩
    change ((base.comp Φ).step { p | ((compEquiv D Φ p.1).1, p.2) ∈ J } L hL).agree i
        (ℓ₁, x') (ℓ₂, y') ↔
      (Φ.step J L hL).agree i (ℓ₁, (compEquiv D Φ x').1) (ℓ₂, (compEquiv D Φ y').1) ∧
        base.agree i (compEquiv D Φ x').2 (compEquiv D Φ y').2
    simp only [agree_step, ih, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hΦ, hbase⟩, h⟩
      refine ⟨⟨hΦ, h.imp_right fun ⟨z, ⟨hΦz, _⟩, hJ⟩ => ⟨(compEquiv D Φ z).1, hΦz, hJ⟩⟩, hbase⟩
    · rintro ⟨⟨hΦ, h⟩, hbase⟩
      refine ⟨⟨hΦ, hbase⟩, h.imp_right fun ⟨c, hΦc, hJ⟩ => ?_⟩
      refine ⟨(compEquiv D Φ).symm (c, (compEquiv D Φ x').2), ?_, ?_⟩
      · simp [hΦc, base.agree_refl]
      · simpa using hJ

/-- Copy index type of the `N`-fold iterated grid cloning transform `gridTransform Φ N`. -/
def gridCopy {C : Type} (Φ : CloningTransform P C) : ℕ → Type
  | 0 => Unit
  | N + 1 => compCopy (gridCopy Φ N) Φ

/-- `N`-fold iterated grid cloning transform `T^N` from the unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.3, Lemma 3.6][Mittal2026]. -/
def gridTransform {C : Type} (Φ : CloningTransform P C) :
    (N : ℕ) → CloningTransform P (gridCopy Φ N)
  | 0 => .id
  | N + 1 => (gridTransform Φ N).comp Φ

/-- Copy count of the `N`-fold iterated grid cloning transform `Φ.gridTransform N`. -/
@[simp, scoped grind =]
theorem copyCount_gridTransform {C : Type} (Φ : CloningTransform P C) (N : ℕ) :
    (Φ.gridTransform N).copyCount = Φ.copyCount ^ N := by
  induction N with
  | zero =>
    change (CloningTransform.id (P := P)).copyCount = Φ.copyCount ^ 0
    simp
  | succ N ih =>
    change ((Φ.gridTransform N).comp Φ).copyCount = Φ.copyCount ^ (N + 1)
    rw [copyCount_comp, ih, pow_succ']

/-- Equivalence identifying `gridCopy Φ N` with `N`-tuples `Fin N → C`. -/
noncomputable def gridEquiv {C : Type} (Φ : CloningTransform P C) :
    (N : ℕ) → gridCopy Φ N ≃ (Fin N → C)
  | 0 =>
      { toFun := fun _ => Fin.elim0
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun i => Fin.elim0 i }
  | N + 1 =>
      (compEquiv (gridCopy Φ N) Φ).trans
        ((Equiv.prodCongrRight fun _ => gridEquiv Φ N).trans (Fin.consEquiv fun _ => C))

/-- Agreement in the `N`-fold iterated grid transform `Φ.gridTransform N` is coordinatewise
agreement under `Φ`. -/
@[simp, scoped grind =]
theorem agree_gridTransform_iff {C : Type} (Φ : CloningTransform P C) (N : ℕ) (i : P)
    (x y : gridCopy Φ N) :
    (Φ.gridTransform N).agree i x y ↔
      ∀ j : Fin N, Φ.agree i (gridEquiv Φ N x j) (gridEquiv Φ N y j) := by
  induction N with
  | zero =>
    dsimp only [gridCopy] at x y
    change (CloningTransform.id (P := P)).agree i x y ↔ _
    simp [agree_id]
  | succ N ih =>
    dsimp only [gridCopy] at x y
    change ((Φ.gridTransform N).comp Φ).agree i x y ↔
      ∀ j : Fin (N + 1),
        Φ.agree i
          (Fin.cons (α := fun _ => C) (compEquiv (gridCopy Φ N) Φ x).1
            (gridEquiv Φ N (compEquiv (gridCopy Φ N) Φ x).2) j)
          (Fin.cons (α := fun _ => C) (compEquiv (gridCopy Φ N) Φ y).1
            (gridEquiv Φ N (compEquiv (gridCopy Φ N) Φ y).2) j)
    rw [agree_comp_iff, ih, Fin.forall_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- **Axis-line characterization of iterated grid cloning agreement** (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.3, Lemma 3.6][Mittal2026]): a function on `N`-tuples `Fin N → C` is
invariant under coordinatewise `Φ.agree i` if and only if it is invariant under replacing any
single coordinate `j : Fin N` by a `Φ.agree i`-equivalent copy index. -/
theorem agree_gridTransform_iff_axisLine {C : Type} {α : Type*} (Φ : CloningTransform P C)
    (N : ℕ) (i : P) (f : (Fin N → C) → α) :
    (∀ u v : Fin N → C, (∀ j : Fin N, Φ.agree i (u j) (v j)) → f u = f v) ↔
      (∀ (j : Fin N) (u : Fin N → C) (c₁ c₂ : C),
        Φ.agree i c₁ c₂ → f (Function.update u j c₁) = f (Function.update u j c₂)) := by
  classical
  constructor
  · intro hf j u c₁ c₂ hc
    apply hf
    intro k
    by_cases hk : k = j
    · subst hk
      simpa using hc
    · simp [Function.update_of_ne hk, Φ.agree_refl]
  · intro hf u v huv
    have hstep : ∀ S : Finset (Fin N),
        f (fun k => if k ∈ S then v k else u k) = f u := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert j₀ S' hj₀ ih =>
        let w : Fin N → C := fun k => if k ∈ S' then v k else u k
        have h1 : (fun k => if k ∈ insert j₀ S' then v k else u k) =
            Function.update w j₀ (v j₀) := funext fun k => by
          by_cases hk : k = j₀ <;> simp [w, hk]
        have h2 : w = Function.update w j₀ (u j₀) := funext fun k => by
          by_cases hk : k = j₀ <;> simp [w, hk, hj₀]
        rw [h1, hf j₀ w (v j₀) (u j₀) (Φ.agree_symm (huv j₀)), ← h2]
        exact ih
    have huniv := hstep Finset.univ
    simpa using huniv.symm

end CloningTransform

end CompAndGrid

section PairConsistency

variable {P : Type*} {Q : P → Type*} {A : P → Type*}

/-- An answer tuple `a` on a cloned game with copy index type `C` is **pair-consistent** on a set
`S` of player-question pairs if whenever two copies `c₁, c₂ : C` give player `i` the same question
`x` with `⟨i, x⟩ ∈ S`, those two copies output the same answer (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.2, Definition 3.4][Mittal2026]). -/
def IsPairConsistent {C : Type} (S : Set (Σ i : P, Q i))
    (y : ∀ p : C × P, Q p.2) (a : ∀ p : C × P, A p.2) : Prop :=
  ∀ (i : P) (x : Q i), ⟨i, x⟩ ∈ S →
    ∀ c₁ c₂ : C, y (c₁, i) = x → y (c₂, i) = x → a (c₁, i) = a (c₂, i)

/-- Defining equivalence for `KPlayerGame.IsPairConsistent`. -/
theorem isPairConsistent_iff {C : Type} (S : Set (Σ i : P, Q i))
    (y : ∀ p : C × P, Q p.2) (a : ∀ p : C × P, A p.2) :
    IsPairConsistent S y a ↔
      ∀ (i : P) (x : Q i), ⟨i, x⟩ ∈ S →
        ∀ c₁ c₂ : C, y (c₁, i) = x → y (c₂, i) = x → a (c₁, i) = a (c₂, i) :=
  Iff.rfl

/-- Every answer tuple is vacuously pair-consistent on the empty set `∅`. -/
@[simp, scoped grind =]
theorem isPairConsistent_empty {C : Type} (y : ∀ p : C × P, Q p.2) (a : ∀ p : C × P, A p.2) :
    IsPairConsistent (∅ : Set (Σ i : P, Q i)) y a ↔ True := by
  simp [IsPairConsistent]

/-- Pair consistency on `insert ⟨i₀, x₀⟩ S` splits into consistency on `⟨i₀, x₀⟩` and on `S`. -/
@[simp, scoped grind =]
theorem isPairConsistent_insert {C : Type} (i₀ : P) (x₀ : Q i₀) (S : Set (Σ i : P, Q i))
    (y : ∀ p : C × P, Q p.2) (a : ∀ p : C × P, A p.2) :
    IsPairConsistent (insert ⟨i₀, x₀⟩ S) y a ↔
      (∀ c₁ c₂ : C, y (c₁, i₀) = x₀ → y (c₂, i₀) = x₀ → a (c₁, i₀) = a (c₂, i₀)) ∧
        IsPairConsistent S y a := by
  constructor
  · intro h
    exact ⟨h i₀ x₀ (Set.mem_insert_self _ _), fun i x hx => h i x (Set.mem_insert_of_mem _ hx)⟩
  · rintro ⟨h0, hS⟩ i x hx c₁ c₂ h1 h2
    rcases Set.mem_insert_iff.mp hx with heq | hxS
    · cases heq
      exact h0 c₁ c₂ h1 h2
    · exact hS i x hxS c₁ c₂ h1 h2

/-- A game `G` has **no `S`-consistent winning answer** under player cloning if there exists a
cloning transform `Φ` and a supported question tuple `y ∈ (Φ.apply G).questions.support` admitting
no `S`-pair-consistent accepting answer tuple `a` (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.2, Definition 3.4][Mittal2026]). -/
def HasNoConsistentWin (G : KPlayerGame P Q A) (S : Set (Σ i : P, Q i)) : Prop :=
  ∃ (C : Type) (Φ : CloningTransform P C) (y : ∀ p : C × P, Q p.2),
    y ∈ (Φ.apply G).questions.support ∧
      ∀ a : ∀ p : C × P, A p.2, (Φ.apply G).accepts y a → ¬ IsPairConsistent S y a

/-- Defining equivalence for `KPlayerGame.HasNoConsistentWin`. -/
theorem hasNoConsistentWin_iff (G : KPlayerGame P Q A) (S : Set (Σ i : P, Q i)) :
    G.HasNoConsistentWin S ↔
      ∃ (C : Type) (Φ : CloningTransform P C) (y : ∀ p : C × P, Q p.2),
        y ∈ (Φ.apply G).questions.support ∧
          ∀ a : ∀ p : C × P, A p.2, (Φ.apply G).accepts y a → ¬ IsPairConsistent S y a :=
  Iff.rfl

/-- Having no `∅`-consistent winning answer is equivalent to `KPlayerGame.IsRefutable`. -/
@[simp, scoped grind =]
theorem hasNoConsistentWin_empty_iff (G : KPlayerGame P Q A) :
    G.HasNoConsistentWin ∅ ↔ G.IsRefutable := by
  simp [hasNoConsistentWin_iff, isRefutable_iff]

/-- `HasNoConsistentWin` is monotone in the consistency set `S`. -/
theorem HasNoConsistentWin.mono {G : KPlayerGame P Q A} {S T : Set (Σ i : P, Q i)}
    (hST : S ⊆ T) (hS : G.HasNoConsistentWin S) : G.HasNoConsistentWin T := by
  obtain ⟨C, Φ, y, hy, hno⟩ := hS
  exact ⟨C, Φ, y, hy, fun a ha hT => hno a ha fun i x hx => hT i x (hST hx)⟩

/-- The `j`-th coordinate extension `ext_j(y)` of a question tuple `y` on `Φ.apply G` to the
`N`-fold grid game `(Φ.gridTransform N).apply G` (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.3, Definition 3.7][Mittal2026]). -/
noncomputable def coordExt {C : Type} (Φ : CloningTransform P C) (N : ℕ) (j : Fin N)
    (y : ∀ p : C × P, Q p.2) : ∀ p : CloningTransform.gridCopy Φ N × P, Q p.2 :=
  fun p => y (CloningTransform.gridEquiv Φ N p.1 j, p.2)

/-- Pointwise evaluation formula for `KPlayerGame.coordExt`. -/
@[simp, scoped grind =]
theorem coordExt_apply {C : Type} (Φ : CloningTransform P C) (N : ℕ) (j : Fin N)
    (y : ∀ p : C × P, Q p.2) (g : CloningTransform.gridCopy Φ N) (i : P) :
    coordExt Φ N j y (g, i) = y (CloningTransform.gridEquiv Φ N g j, i) := by
  rw [coordExt]

/-- **Support preservation under coordinate extension** (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.3, Lemma 3.8(i)][Mittal2026]): if `y` lies in the support of
`Φ.apply G`, then every coordinate extension `coordExt Φ N j y` lies in the support of
`(Φ.gridTransform N).apply G`. -/
theorem coordExt_mem_support {C : Type} (G : KPlayerGame P Q A) (Φ : CloningTransform P C)
    (N : ℕ) (j : Fin N) {y : ∀ p : C × P, Q p.2} (hy : y ∈ (Φ.apply G).questions.support) :
    coordExt Φ N j y ∈ ((Φ.gridTransform N).apply G).questions.support := by
  rw [CloningTransform.mem_support_apply_iff] at hy ⊢
  refine ⟨fun g => hy.1 (CloningTransform.gridEquiv Φ N g j), fun i g₁ g₂ hag => ?_⟩
  rw [CloningTransform.agree_gridTransform_iff] at hag
  exact hy.2 i _ _ (hag j)

/-- **Combinatorial-line winning pullback** (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.3, Lemma 3.8(ii)][Mittal2026]): if `b` is an accepting answer tuple for
`coordExt Φ N j y` in `(Φ.gridTransform N).apply G`, and `W ⊆ Fin N` contains `j`, then
restricting `b` along the combinatorial line `c ↦ (k ↦ if k ∈ W then c else bg k)` produces an
accepting answer tuple for `y` in `Φ.apply G`. -/
theorem accepts_combLine_of_accepts_coordExt {C : Type} (G : KPlayerGame P Q A)
    (Φ : CloningTransform P C) (N : ℕ) {j : Fin N} {W : Finset (Fin N)} (hj : j ∈ W)
    (bg : Fin N → C) {y : ∀ p : C × P, Q p.2}
    {b : ∀ p : CloningTransform.gridCopy Φ N × P, A p.2}
    (hb : ((Φ.gridTransform N).apply G).accepts (coordExt Φ N j y) b) :
    (Φ.apply G).accepts y (fun p =>
      b ((CloningTransform.gridEquiv Φ N).symm (fun k => if k ∈ W then p.1 else bg k), p.2)) := by
  classical
  rw [CloningTransform.apply_accepts_iff] at hb ⊢
  refine ⟨fun c => ?_, fun i c₁ c₂ hag => ?_⟩
  · have hcopy := hb.1 ((CloningTransform.gridEquiv Φ N).symm (fun k => if k ∈ W then c else bg k))
    have hq : (fun i => coordExt Φ N j y
        ((CloningTransform.gridEquiv Φ N).symm (fun k => if k ∈ W then c else bg k), i)) =
        fun i => y (c, i) := by
      funext i
      rw [coordExt_apply, Equiv.apply_symm_apply, ite_eq_left hj]
    rwa [hq] at hcopy
  · apply hb.2 i
    rw [CloningTransform.agree_gridTransform_iff]
    intro k
    simp only [Equiv.apply_symm_apply]
    split_ifs
    · exact hag
    · exact Φ.agree_refl i (bg k)

/-- Gluing all `N` coordinate extensions `coordExt Φ N j y` along the player-copy pairs where
player `i₀` sees `x₀` in every grid coordinate lies in the support of the cloned grid game
(unrefereed ECCC preprint [Mittal, TR26-372, Section 3.3, proof of Lemma 3.5][Mittal2026]). -/
private theorem coordExt_step_mem_support {C : Type} (G : KPlayerGame P Q A)
    (Φ : CloningTransform P C) (N : ℕ) (hN : 1 ≤ N) (i₀ : P) (x₀ : Q i₀)
    {y : ∀ p : C × P, Q p.2} (hy : y ∈ (Φ.apply G).questions.support) :
    (fun ⟨⟨j, g⟩, i⟩ => coordExt Φ N j y (g, i)) ∈
      (((Φ.gridTransform N).step
        { p | p.2 = i₀ ∧ ∀ k : Fin N, y (CloningTransform.gridEquiv Φ N p.1 k, i₀) = x₀ }
        N hN).apply G).questions.support := by
  rw [PMF.mem_support_iff, CloningTransform.apply_step_questions_apply, ← PMF.mem_support_iff,
    mem_support_clone_iff]
  refine ⟨fun j => G.coordExt_mem_support Φ N j hy, fun j₁ j₂ ⟨g, i⟩ ⟨rfl, hgx⟩ => ?_⟩
  simp only [coordExt_apply]
  exact (hgx j₁).trans (hgx j₂).symm

/-- **Pair-consistency elimination step** (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.2, Lemma 3.5][Mittal2026]): if `G` admits no
`(insert ⟨i₀, x₀⟩ S)`-consistent winning answer under player cloning, then `G` admits no
`S`-consistent winning answer under player cloning. Uses Shelah's primitive-recursive
Hales-Jewett theorem (`Cslib.Combinatorics.RamseyAdditive.hales_jewett_combLine`). -/
theorem hasNoConsistentWin_drop_pair (G : KPlayerGame P Q A) (i₀ : P) [Finite (A i₀)] (x₀ : Q i₀)
    (S : Set (Σ i : P, Q i)) (h : G.HasNoConsistentWin (insert ⟨i₀, x₀⟩ S)) :
    G.HasNoConsistentWin S := by
  classical
  obtain ⟨C, Φ, y, hy, hno⟩ := h
  have : Finite C := Φ.finiteCopy
  by_cases hA : IsEmpty (A i₀)
  · exact ⟨C, Φ, y, hy, fun a _ _ => hA.false (a (Classical.choice Φ.nonemptyCopy, i₀))⟩
  let B := { c : C // y (c, i₀) = x₀ }
  by_cases hB : IsEmpty B
  · exact ⟨C, Φ, y, hy, fun a ha hS => hno a ha <| (isPairConsistent_insert i₀ x₀ S y a).mpr
      ⟨fun c₁ _ h1 _ => (hB.false ⟨c₁, h1⟩).elim, hS⟩⟩
  let _ : Fintype B := Fintype.ofFinite B
  let _ : Fintype (A i₀) := Fintype.ofFinite (A i₀)
  obtain ⟨hN1, hHJ⟩ := Cslib.Combinatorics.RamseyAdditive.hales_jewett_combLine
    (Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hB))
    (Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hA))
  let N := Cslib.Combinatorics.RamseyAdditive.shelahHJ (Fintype.card B) (Fintype.card (A i₀))
  let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
  let eA : A i₀ ≃ Fin (Fintype.card (A i₀)) := Fintype.equivFin (A i₀)
  let J : Set (CloningTransform.gridCopy Φ N × P) :=
    { p | p.2 = i₀ ∧ ∀ k : Fin N, y (CloningTransform.gridEquiv Φ N p.1 k, i₀) = x₀ }
  let y' : ∀ p : (Fin N × CloningTransform.gridCopy Φ N) × P, Q p.2 :=
    fun ⟨⟨j, g⟩, i⟩ => coordExt Φ N j y (g, i)
  refine ⟨Fin N × CloningTransform.gridCopy Φ N, (Φ.gridTransform N).step J N hN1, y',
    G.coordExt_step_mem_support Φ N hN1 i₀ x₀ hy, fun b hb hSb => ?_⟩
  rw [CloningTransform.apply_step_accepts, clone_accepts] at hb
  let embed (w : Fin N → Fin (Fintype.card B)) : CloningTransform.gridCopy Φ N :=
    (CloningTransform.gridEquiv Φ N).symm (fun k => (eB.symm (w k)).val)
  obtain ⟨c₀, L, ⟨W, f, hWne, hL⟩, hmono⟩ :=
    hHJ fun w => eA (b ((⟨0, hN1⟩, embed w), i₀))
  obtain ⟨j₀, hj₀⟩ := hWne
  let bg : Fin N → C := fun k => (eB.symm (f k)).val
  let line (c : C) : CloningTransform.gridCopy Φ N :=
    (CloningTransform.gridEquiv Φ N).symm (fun k => if k ∈ W then c else bg k)
  let a : ∀ p : C × P, A p.2 := fun p => b ((j₀, line p.1), p.2)
  refine hno a (G.accepts_combLine_of_accepts_coordExt Φ N hj₀ bg (hb.1 j₀))
    ((isPairConsistent_insert i₀ x₀ S y a).mpr ⟨fun c₁ c₂ h1 h2 => ?_, ?_⟩)
  · have hval (c : C) (hc : y (c, i₀) = x₀) : a (c, i₀) = eA.symm c₀ := by
      have hline : line c = embed (L (eB ⟨c, hc⟩)) := by
        apply congrArg (CloningTransform.gridEquiv Φ N).symm
        funext k
        rw [hL (eB ⟨c, hc⟩) k]
        split_ifs <;> simp [bg]
      have hmemJ : (embed (L (eB ⟨c, hc⟩)), i₀) ∈ J :=
        ⟨rfl, fun k => by
          dsimp only [embed]
          rw [Equiv.apply_symm_apply]
          exact (eB.symm (L (eB ⟨c, hc⟩) k)).property⟩
      have hstep : b ((j₀, line c), i₀) = b ((⟨0, hN1⟩, embed (L (eB ⟨c, hc⟩))), i₀) := by
        rw [hline]
        exact hb.2 j₀ ⟨0, hN1⟩ (embed (L (eB ⟨c, hc⟩)), i₀) hmemJ
      change b ((j₀, line c), i₀) = eA.symm c₀
      rw [hstep, ← hmono (eB ⟨c, hc⟩)]
      exact (eA.symm_apply_apply _).symm
    exact (hval c₁ h1).trans (hval c₂ h2).symm
  · intro i x hx c₁ c₂ h1 h2
    have hq (c : C) : y' ((j₀, line c), i) = y (c, i) := by
      dsimp only [y', line]
      rw [coordExt_apply, Equiv.apply_symm_apply, ite_eq_left hj₀]
    exact hSb i x hx (j₀, line c₁) (j₀, line c₂) ((hq c₁).trans h1) ((hq c₂).trans h2)

end PairConsistency

section MainTheorems

variable {P : Type*} [Finite P] {Q : P → Type*} {A : P → Type*} [∀ i, Finite (Q i)]

/-- Any finite `k`-player game with `G.value < 1` has no universally pair-consistent winning
answer under player cloning (base case `S = Set.univ` in unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.2, proof of Proposition 3.3][Mittal2026]). -/
theorem hasNoConsistentWin_univ_of_value_lt_one (G : KPlayerGame P Q A) (hlt : G.value < 1) :
    G.HasNoConsistentWin Set.univ := by
  classical
  let Supp := { q // q ∈ G.questions.support }
  have : Finite Supp := Subtype.finite
  let _ : Fintype Supp := Fintype.ofFinite Supp
  have hMpos : 0 < Fintype.card Supp := Fintype.card_pos_iff.mpr <|
    let ⟨q, hq⟩ := G.questions.support_nonempty
    ⟨⟨q, hq⟩⟩
  let M := Fintype.card Supp
  let eS : Supp ≃ Fin M := Fintype.equivFin Supp
  let Φ : CloningTransform P (Fin M × Unit) := CloningTransform.id.step ∅ M hMpos
  let y : ∀ p : (Fin M × Unit) × P, Q p.2 := fun p => (eS.symm p.1.1).val p.2
  have hy : y ∈ (Φ.apply G).questions.support := by
    rw [CloningTransform.mem_support_apply_iff]
    refine ⟨fun c => (eS.symm c.1).property, fun i ⟨ℓ₁, u₁⟩ ⟨ℓ₂, u₂⟩ hag => ?_⟩
    simp only [Φ, CloningTransform.agree_step, CloningTransform.agree_id, Set.mem_empty_iff_false,
      and_false, exists_false, or_false, true_and] at hag
    subst hag
    rfl
  refine ⟨Fin M × Unit, Φ, y, hy, fun a ha hcons => ?_⟩
  let f : ∀ i : P, Q i → A i := fun i =>
    Function.extend (fun ℓ : Fin M => y ((ℓ, ()), i)) (fun ℓ => a ((ℓ, ()), i))
      (fun _ => a ((⟨0, hMpos⟩, ()), i))
  obtain ⟨q, hq, hnot⟩ := (G.value_lt_one_iff.mp hlt) f
  let ℓ := eS ⟨q, hq⟩
  have hqeq : (fun i => y ((ℓ, ()), i)) = q := funext fun i => by
    simp [y, ℓ]
  have hfeq : (fun i => f i (q i)) = fun i => a ((ℓ, ()), i) := funext fun i => by
    have hex : ∃ ℓ' : Fin M, y ((ℓ', ()), i) = q i := ⟨ℓ, congrFun hqeq i⟩
    simp only [f, Function.extend_def, hex, ↓reduceDIte]
    exact hcons i (q i) (Set.mem_univ _) (hex.choose, ()) (ℓ, ()) hex.choose_spec (congrFun hqeq i)
  have hacc := (CloningTransform.apply_accepts_iff Φ G y a).mp ha |>.1 (ℓ, ())
  rw [hqeq, ← hfeq] at hacc
  exact hnot hacc

/-- **Refutability characterization** (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.1, Proposition 3.3][Mittal2026], proved in Sections 3.2-3.3): every
finite `k`-player game with `G.value < 1` is refutable via finitely many player-cloning steps. -/
theorem isRefutable_of_value_lt_one [∀ i, Finite (A i)] (G : KPlayerGame P Q A)
    (hlt : G.value < 1) : G.IsRefutable := by
  classical
  have : Finite (Σ i : P, Q i) := Finite.instSigma
  let _ : Fintype (Σ i : P, Q i) := Fintype.ofFinite (Σ i : P, Q i)
  have hmain : ∀ S : Finset (Σ i : P, Q i), G.HasNoConsistentWin (S : Set (Σ i : P, Q i)) →
      G.IsRefutable := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simpa only [Finset.coe_empty, hasNoConsistentWin_empty_iff] using id
    | @insert p S' _ ih =>
      intro hS
      rw [Finset.coe_insert] at hS
      exact ih (G.hasNoConsistentWin_drop_pair p.1 p.2 (S' : Set _) hS)
  exact hmain Finset.univ (by simpa using G.hasNoConsistentWin_univ_of_value_lt_one hlt)

/-- **Exact equivalence between refutability and non-unit value** (unrefereed ECCC preprint
[Mittal, TR26-372, Section 3.1, Proposition 3.3][Mittal2026], proved in Sections 3.2-3.3). -/
theorem isRefutable_iff_value_lt_one [∀ i, Finite (A i)] (G : KPlayerGame P Q A) :
    G.IsRefutable ↔ G.value < 1 :=
  ⟨G.value_lt_one_of_isRefutable, G.isRefutable_of_value_lt_one⟩

/-- **Exponential parallel repetition for all finite `k`-player games** (unrefereed ECCC preprint
[Mittal, TR26-372, Theorem 1.1][Mittal2026], exposing a proof by Gemini, 2026): if a finite
`k`-player game `G` satisfies `G.value < 1`, then there exists `c > 0` such that
`(G.pow n).value ≤ Real.exp (-c * n)` for every `n : ℕ`. -/
theorem exists_exp_decay_of_value_lt_one [∀ i, Finite (A i)] (G : KPlayerGame P Q A)
    (hlt : G.value < 1) :
    ∃ c > 0, ∀ n : ℕ, (G.pow n).value ≤ Real.exp (-c * (n : ℝ)) :=
  G.exists_exp_decay_of_isRefutable (G.isRefutable_of_value_lt_one hlt)

/-- **Asymptotic parallel-repetition vanishing for all finite `k`-player games** (corollary of
`exists_exp_decay_of_value_lt_one`, unrefereed ECCC preprint
[Mittal, TR26-372, Theorem 1.1][Mittal2026]): if `G.value < 1`, then `(G.pow n).value → 0` as
`n → ∞`. -/
theorem tendsto_value_pow_zero_of_value_lt_one [∀ i, Finite (A i)] (G : KPlayerGame P Q A)
    (hlt : G.value < 1) :
    Filter.Tendsto (fun n : ℕ => (G.pow n).value) Filter.atTop (nhds 0) := by
  obtain ⟨c, hc, hbound⟩ := G.exists_exp_decay_of_value_lt_one hlt
  refine squeeze_zero (fun n => (G.pow n).value_nonneg) hbound ?_
  have hlin : Filter.Tendsto (fun n : ℕ => -c * (n : ℝ)) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp hlin

/-! ### Boundary and non-vacuity witnesses -/

/-- `k = 0` boundary witness: `exists_exp_decay_of_value_lt_one` requires no `[Nonempty P]`. -/
private example :
    ∃ c > 0, ∀ n : ℕ,
      (({ questions := PMF.pure (fun i : Empty => Empty.elim i)
          accepts := fun _ _ => False } :
        KPlayerGame Empty (fun _ => Unit) (fun _ => Unit)).pow n).value ≤
        Real.exp (-c * (n : ℝ)) := by
  let G : KPlayerGame Empty (fun _ => Unit) (fun _ => Unit) :=
    { questions := PMF.pure (fun i => Empty.elim i)
      accepts := fun _ _ => False }
  exact G.exists_exp_decay_of_value_lt_one (G.value_lt_one_iff.mpr fun _ =>
    ⟨fun i => Empty.elim i, by simp [G], id⟩)

/-- `k = 1` and empty answer alphabet boundary witness. -/
private example :
    Filter.Tendsto (fun n : ℕ =>
      (({ questions := PMF.pure (fun _ : Unit => ())
          accepts := fun _ _ => True } :
        KPlayerGame Unit (fun _ => Unit) (fun _ => Empty)).pow n).value)
      Filter.atTop (nhds 0) := by
  let G : KPlayerGame Unit (fun _ => Unit) (fun _ => Empty) :=
    { questions := PMF.pure (fun _ => ())
      accepts := fun _ _ => True }
  exact G.tendsto_value_pow_zero_of_value_lt_one (G.value_lt_one_iff.mpr fun f =>
    (f () ()).elim)

/-- Non-vacuity witness on `antiCorrelationGame 3`: exponential decay and vanishing hold. -/
private example :
    Filter.Tendsto (fun n : ℕ => ((antiCorrelationGame 3).pow n).value) Filter.atTop (nhds 0) :=
  (antiCorrelationGame 3).tendsto_value_pow_zero_of_value_lt_one
    ((antiCorrelationGame 3).value_lt_one_of_isRefutable isRefutable_antiCorrelationGame_three)

end MainTheorems

end Cslib.PCP.KPlayerGame
