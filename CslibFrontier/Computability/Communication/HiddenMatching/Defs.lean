/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Asymmetric
public import CslibFrontier.Computability.Communication.OneWay
public import CslibFrontier.Computability.Communication.Randomized
public import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Hidden Matching, Boolean Hidden Matching, and one-way classical protocols

This module defines the communication problems and classical one-way protocol interfaces used to
establish exponential separations between one-way quantum and public-coin classical communication
complexity:

1. **Relational Hidden Matching (`HM_n`)** [BarYossefJayramKerenidis2004]: Alice holds
   `x : BitString (2 * n)`, Bob holds an undirected perfect matching `M : PerfectMatching n`
   (a fixed-point-free involution on `Fin (2 * n)`), and Bob must output an edge `{i, j}` of `M`
   together with its parity `x i ^^ x j` (`HMOutput`, `hmRel`).
2. **Partial Boolean Hidden Matching (`BHM_{n, m}`)** [GavinskyKempeKerenidisRazDeWolf2007]:
   Alice holds `x : BitString (2 * n)` and Bob holds `y : BHMInputB n m` consisting of
   an ordered `m`-edge vertex-disjoint matching `M : PartialMatching n m` (equivalently an
   `m × 2n` weight-2 row-disjoint Boolean matrix) and a target string `w : BitString m`, under the
   promise that either `M x = w` (`bhmYes`) or `M x = !w` (`bhmNo`). The classical lower bound
   uses `m = ⌊n / 2⌋`, avoiding the odd-`n` full-matching parity loophole at `m = n`.
3. **One-way protocol bridge (`Protocol.IsOneWay`, `Protocol.toOneWay`, `PublicCoin.toOneWay`)**:
   imports `OneWayProtocol` and `OneWayPublicCoin` from `Communication.OneWay` and bridges them to
   canonical `Cslib.Communication.Protocol` and `Cslib.Communication.PublicCoin` restricted to
   one-way trees.

## Main definitions

* `Cslib.Communication.PerfectMatching`: undirected perfect matchings on `2 * n` vertices.
* `Cslib.Communication.PartialMatching`: ordered `m`-edge matchings on `2 * n` vertices, with
  `PartialMatching.left`, `PartialMatching.right`, `PartialMatching.parityVec`,
  `PartialMatching.edgeVertices`, and conversions to/from `PerfectMatching`.
* `Cslib.Communication.HMOutput`, `Cslib.Communication.hmRel`: the relational Hidden Matching
  problem `HM_n`.
* `Cslib.Communication.BHMInputB`, `Cslib.Communication.bhmYes`, `Cslib.Communication.bhmNo`,
  `Cslib.Communication.bhmPromise`, `Cslib.Communication.bhmRel`: the partial Boolean Hidden
  Matching problem `BHM_{n, m}`.
* `Cslib.Communication.Protocol.IsOneWay`, `Cslib.Communication.Protocol.toOneWay`,
  `Cslib.Communication.PublicCoin.toOneWay`: bridge between one-way `Cslib.Communication.Protocol` /
  `PublicCoin` trees and `OneWayProtocol` / `OneWayPublicCoin` (from `Communication.OneWay`).

## Main results

* `Cslib.Communication.disjoint_bhmYes_bhmNo`: `bhmYes n m` and `bhmNo n m` are disjoint for
  `0 < m`.
* `Cslib.Communication.Protocol.run_toOneWay`, `Cslib.Communication.Protocol.bits_toOneWay_le`:
  every one-way `Communication.Protocol` compiles to a `OneWayProtocol` of bit cost at most
  its depth.
* `Cslib.Communication.PublicCoin.toOneWay_solves`,
  `Cslib.Communication.PublicCoin.toOneWay_cost`,
  `Cslib.Communication.PublicCoin.toOneWay_cost_le`: every one-way `Communication.PublicCoin`
  protocol induces a `OneWayPublicCoin` protocol with the same error, exact worst-case cost
  `PMF.maxCost Protocol.aliceBits μ`, and cost at most its depth.

## References

* [Z. Bar-Yossef, T. S. Jayram, I. Kerenidis, *Exponential Separation of Quantum and Classical
  One-Way Communication Complexity*][BarYossefJayramKerenidis2004]
* [D. Gavinsky, J. Kempe, I. Kerenidis, R. Raz, R. de Wolf, *Exponential Separations for One-Way
  Quantum Communication Complexity, with Applications to Cryptography*]
  [GavinskyKempeKerenidisRazDeWolf2007]
-/

public section

namespace Cslib.Communication

open Finset Probability

/-! ### 1. Perfect and partial matchings on `2n` vertices -/

/-- An undirected **perfect matching** on `2 * n` vertices: a fixed-point-free involution on
`Fin (2 * n)`. -/
@[ext]
structure PerfectMatching (n : ℕ) where
  /-- The unique vertex matched to `i`. -/
  partner : Fin (2 * n) → Fin (2 * n)
  /-- Matching is symmetric: the partner of `i`'s partner is `i`. -/
  involutive : Function.Involutive partner
  /-- No vertex is matched to itself. -/
  no_fixed : ∀ i, partner i ≠ i

namespace PerfectMatching

variable {n : ℕ}

/-- Symmetry of matching incidence. -/
theorem partner_eq_iff (M : PerfectMatching n) {i j : Fin (2 * n)} :
    M.partner i = j ↔ M.partner j = i :=
  ⟨fun h => h ▸ M.involutive i, fun h => h ▸ M.involutive j⟩

end PerfectMatching

/-- An ordered **`m`-edge partial matching** on `2 * n` vertices: `m` vertex-disjoint unordered
edges `{left r, right r}` stored in canonical orientation `left r < right r`. Equivalently, an
`m × 2n` Boolean matrix whose rows each have Hamming weight `2` and pairwise disjoint supports
[GavinskyKempeKerenidisRazDeWolf2007]. -/
@[ext]
structure PartialMatching (n m : ℕ) where
  /-- Injection assigning to each edge `r` its two distinct endpoints `(r, false)` and `(r, true)`.
  -/
  embed : Fin m × Bool ↪ Fin (2 * n)
  /-- Canonical orientation of each edge: the `false` endpoint is strictly smaller than the `true`
  endpoint. -/
  ordered : ∀ r : Fin m, embed (r, false) < embed (r, true)

namespace PartialMatching

variable {n m : ℕ}

instance : DecidableEq (PartialMatching n m) := fun M₁ M₂ =>
  decidable_of_iff (M₁.embed = M₂.embed)
    ⟨fun h => PartialMatching.ext h, fun h => congrArg PartialMatching.embed h⟩

noncomputable instance : Fintype (PartialMatching n m) :=
  Fintype.ofEquiv
    {e : Fin m × Bool ↪ Fin (2 * n) // ∀ r : Fin m, e (r, false) < e (r, true)}
    { toFun := fun ⟨e, h⟩ => ⟨e, h⟩
      invFun := fun M => ⟨M.embed, M.ordered⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

/-- The smaller endpoint of the `r`-th edge of `M`. -/
@[expose] def left (M : PartialMatching n m) (r : Fin m) : Fin (2 * n) :=
  M.embed (r, false)

/-- The larger endpoint of the `r`-th edge of `M`. -/
@[expose] def right (M : PartialMatching n m) (r : Fin m) : Fin (2 * n) :=
  M.embed (r, true)

theorem left_lt_right (M : PartialMatching n m) (r : Fin m) : M.left r < M.right r :=
  M.ordered r

theorem left_ne_right (M : PartialMatching n m) (r : Fin m) : M.left r ≠ M.right r :=
  (M.left_lt_right r).ne

/-- Matrix-vector product `M x` over `𝔽₂`: the `r`-th bit is the XOR of `x` on the `r`-th edge. -/
@[expose] def parityVec (M : PartialMatching n m) (x : BitString (2 * n)) : BitString m :=
  fun r => x (M.left r) ^^ x (M.right r)

/-- The vertex set covered by the subset `T` of edges of `M`. -/
@[expose] def edgeVertices (M : PartialMatching n m) (T : Finset (Fin m)) : Finset (Fin (2 * n)) :=
  (T ×ˢ (Finset.univ : Finset Bool)).image M.embed

theorem mem_edgeVertices_iff (M : PartialMatching n m) (T : Finset (Fin m)) (v : Fin (2 * n)) :
    v ∈ M.edgeVertices T ↔ ∃ r ∈ T, v = M.left r ∨ v = M.right r := by
  simp only [edgeVertices, mem_image, mem_product, mem_univ, and_true, Prod.exists,
    Bool.exists_bool, left, right]
  constructor
  · rintro ⟨r, ⟨hr, rfl⟩ | ⟨hr, rfl⟩⟩
    · exact ⟨r, hr, Or.inl rfl⟩
    · exact ⟨r, hr, Or.inr rfl⟩
  · rintro ⟨r, hr, rfl | rfl⟩
    · exact ⟨r, Or.inl ⟨hr, rfl⟩⟩
    · exact ⟨r, Or.inr ⟨hr, rfl⟩⟩

theorem card_edgeVertices (M : PartialMatching n m) (T : Finset (Fin m)) :
    #(M.edgeVertices T) = 2 * #T := by
  rw [edgeVertices, card_image_of_injective _ M.embed.injective, card_product, card_univ,
    Fintype.card_bool, mul_comm]

/-- A full `n`-edge `PartialMatching n n` covers all `2 * n` vertices bijectively. -/
@[expose] noncomputable def equivFull (M : PartialMatching n n) : Fin n × Bool ≃ Fin (2 * n) :=
  Equiv.ofBijective M.embed
    ((Fintype.bijective_iff_injective_and_card M.embed).mpr
      ⟨M.embed.injective, by simp [mul_comm]⟩)

@[simp] theorem equivFull_apply (M : PartialMatching n n) (p : Fin n × Bool) :
    M.equivFull p = M.embed p := by
  rfl

/-- Forget edge ordering of a full `PartialMatching n n` to obtain a `PerfectMatching n`. -/
@[expose] noncomputable def toPerfectMatching (M : PartialMatching n n) : PerfectMatching n where
  partner i :=
    let p := M.equivFull.symm i
    M.equivFull (p.fst, !p.snd)
  involutive i := by
    dsimp only
    rw [Equiv.symm_apply_apply]
    simp only [Bool.not_not, Prod.mk.eta, Equiv.apply_symm_apply]
  no_fixed i h := by
    have h' := congrArg M.equivFull.symm h
    rw [Equiv.symm_apply_apply] at h'
    have hb := congrArg Prod.snd h'
    exact Bool.not_ne_self _ hb

theorem toPerfectMatching_partner_left (M : PartialMatching n n) (r : Fin n) :
    M.toPerfectMatching.partner (M.left r) = M.right r := by
  have hl : M.equivFull (r, false) = M.left r := rfl
  have hr : M.equivFull (r, true) = M.right r := rfl
  dsimp only [toPerfectMatching]
  rw [← hl, Equiv.symm_apply_apply]
  exact hr

theorem toPerfectMatching_partner_right (M : PartialMatching n n) (r : Fin n) :
    M.toPerfectMatching.partner (M.right r) = M.left r := by
  have h := M.toPerfectMatching_partner_left r
  exact M.toPerfectMatching.partner_eq_iff.mp h

end PartialMatching

namespace PerfectMatching

variable {n : ℕ}

/-- The set of smaller endpoints of edges of `M : PerfectMatching n`. -/
@[expose] def leftVertices (M : PerfectMatching n) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i => i < M.partner i

/-- A perfect matching on `2 * n` vertices has exactly `n` smaller endpoints. -/
theorem card_leftVertices (M : PerfectMatching n) : #(M.leftVertices) = n := by
  have hcompl : (M.leftVertices)ᶜ = M.leftVertices.image M.partner := by
    ext i
    simp only [leftVertices, mem_compl, mem_filter, mem_univ, true_and, mem_image, not_lt]
    constructor
    · intro hi
      refine ⟨M.partner i, ?_, M.involutive i⟩
      rw [M.involutive i]
      exact lt_of_le_of_ne hi (M.no_fixed i)
    · rintro ⟨j, hj, rfl⟩
      rw [M.involutive j]
      exact hj.le
  have hinj : Function.Injective M.partner := M.involutive.injective
  have hsum : #(M.leftVertices) + #(M.leftVertices)ᶜ = 2 * n := by
    rw [card_add_card_compl, Fintype.card_fin]
  rw [hcompl, card_image_of_injective _ hinj] at hsum
  omega

/-- Deterministically order the `n` edges of a `PerfectMatching n` into a `PartialMatching n n`. -/
@[expose] noncomputable def toPartialMatching (M : PerfectMatching n) : PartialMatching n n :=
  let e : Fin n ≃ M.leftVertices := (M.leftVertices.equivFinOfCardEq M.card_leftVertices).symm
  { embed :=
      ⟨fun p => if p.snd then M.partner (e p.fst).val else (e p.fst).val, by
        intro p₁ p₂ h
        have hp₁ : (e p₁.fst).val < M.partner (e p₁.fst).val :=
          (mem_filter.mp (show (e p₁.fst).val ∈ M.leftVertices from (e p₁.fst).property)).2
        have hp₂ : (e p₂.fst).val < M.partner (e p₂.fst).val :=
          (mem_filter.mp (show (e p₂.fst).val ∈ M.leftVertices from (e p₂.fst).property)).2
        rcases p₁ with ⟨r₁, b₁⟩
        rcases p₂ with ⟨r₂, b₂⟩
        cases b₁ <;> cases b₂
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          exact Prod.ext (e.injective (Subtype.ext h)) rfl
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have h1 : M.partner (e r₁).val = (e r₂).val := by
            rw [h, M.involutive]
          have hlt : (e r₁).val < (e r₁).val :=
            lt_trans hp₁ (h1.symm ▸ lt_of_lt_of_eq hp₂ h.symm)
          exact False.elim (lt_irrefl _ hlt)
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have h1 : (e r₁).val = M.partner (e r₂).val := by
            rw [← h, M.involutive]
          have hlt : (e r₂).val < (e r₂).val :=
            lt_trans hp₂ (h1 ▸ lt_of_lt_of_eq hp₁ h)
          exact False.elim (lt_irrefl _ hlt)
        · simp only [↓reduceIte] at h
          exact Prod.ext (e.injective (Subtype.ext (M.involutive.injective h))) rfl⟩
    ordered := fun r => by
      exact (mem_filter.mp (show (e r).val ∈ M.leftVertices from (e r).property)).2 }

theorem toPartialMatching_partner_left (M : PerfectMatching n) (r : Fin n) :
    M.partner (M.toPartialMatching.left r) = M.toPartialMatching.right r := by
  rfl

end PerfectMatching

/-! ### 2. Relational Hidden Matching (`HM_n`) and Partial Boolean Hidden Matching (`BHM_{n, m}`) -/

/-- An output `(fst, snd, parity)` of the Hidden Matching problem `HM_n`: two vertices forming an
edge of Bob's matching together with the XOR of Alice's bits on those two vertices. -/
@[ext]
structure HMOutput (n : ℕ) where
  /-- First endpoint of the reported matching edge. -/
  fst : Fin (2 * n)
  /-- Second endpoint of the reported matching edge. -/
  snd : Fin (2 * n)
  /-- Reported parity `x fst ^^ x snd`. -/
  parity : Bool
  deriving DecidableEq

/-- **Relational Hidden Matching (`HM_n`)** [BarYossefJayramKerenidis2004]:
`out` is valid on Alice's string `x : BitString (2 * n)` and Bob's perfect matching
`M : PerfectMatching n` iff `{out.fst, out.snd}` is an edge of `M` and
`x out.fst ^^ x out.snd = out.parity`. -/
@[expose] def hmRel (n : ℕ) (x : BitString (2 * n)) (M : PerfectMatching n) (out : HMOutput n) :
    Prop :=
  M.partner out.fst = out.snd ∧ (x out.fst ^^ x out.snd) = out.parity

/-- Bob's input `(matching, target)` to the Boolean Hidden Matching problem `BHM_{n, m}`
[GavinskyKempeKerenidisRazDeWolf2007]. -/
@[ext]
structure BHMInputB (n m : ℕ) where
  /-- Bob's ordered `m`-edge partial matching on `2 * n` vertices. -/
  matching : PartialMatching n m
  /-- Bob's target parity string `w : BitString m`. -/
  target : BitString m
  deriving DecidableEq

noncomputable instance (n m : ℕ) : Fintype (BHMInputB n m) :=
  Fintype.ofEquiv (PartialMatching n m × BitString m)
    { toFun := fun p => ⟨p.fst, p.snd⟩
      invFun := fun y => (y.matching, y.target)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

/-- YES instances of `BHM_{n, m}`: `M x ⊕ w = 0^m`, i.e., `M.parityVec x = w`. -/
@[expose] def bhmYes (n m : ℕ) : Set (BitString (2 * n) × BHMInputB n m) :=
  {q | q.snd.matching.parityVec q.fst = q.snd.target}

/-- NO instances of `BHM_{n, m}`: `M x ⊕ w = 1^m`, i.e., `M.parityVec x = !w`. -/
@[expose] def bhmNo (n m : ℕ) : Set (BitString (2 * n) × BHMInputB n m) :=
  {q | q.snd.matching.parityVec q.fst = fun r => !q.snd.target r}

/-- The promise domain of `BHM_{n, m}`: `M x ⊕ w ∈ {0^m, 1^m}`. -/
@[expose] def bhmPromise (n m : ℕ) : Set (BitString (2 * n) × BHMInputB n m) :=
  bhmYes n m ∪ bhmNo n m

/-- For `0 < m`, `bhmYes n m` and `bhmNo n m` are disjoint. -/
theorem disjoint_bhmYes_bhmNo {n m : ℕ} (hm : 0 < m) :
    Disjoint (bhmYes n m) (bhmNo n m) := by
  rw [Set.disjoint_left]
  intro q hyes hno
  have h0 : q.snd.matching.parityVec q.fst ⟨0, hm⟩ = q.snd.target ⟨0, hm⟩ :=
    congrFun hyes ⟨0, hm⟩
  have h1 : q.snd.matching.parityVec q.fst ⟨0, hm⟩ = !q.snd.target ⟨0, hm⟩ :=
    congrFun hno ⟨0, hm⟩
  exact Bool.not_ne_self (q.snd.target ⟨0, hm⟩) (h1.symm.trans h0)

/-- The relation of the partial Boolean Hidden Matching problem `BHM_{n, m}` (assuming `0 < m`):
on `bhmYes n m` the unique valid output is `false`, on `bhmNo n m` it is `true`, and off the promise
any output is accepted. When `m = 0`, `bhmYes n 0 = bhmNo n 0 = Set.univ`, so
`bhmRel n 0 x y b ↔ False`. -/
@[expose] def bhmRel (n m : ℕ) (x : BitString (2 * n)) (y : BHMInputB n m) (b : Bool) : Prop :=
  ((x, y) ∈ bhmYes n m → b = false) ∧ ((x, y) ∈ bhmNo n m → b = true)

/-! ### 3. Bridge from canonical `Communication.Protocol` and `Communication.PublicCoin` -/

namespace Protocol

variable {X Y Z : Type*}

/-- A deterministic `Protocol` in which Alice never speaks (Bob's local computation phase). -/
@[expose] def NoAlice : Protocol X Y Z → Prop
  | .output _ => True
  | .alice _ _ _ => False
  | .bob _ p₀ p₁ => p₀.NoAlice ∧ p₁.NoAlice

/-- A deterministic `Protocol` is **one-way** (Alice-to-Bob) when Alice speaks only before Bob
ever speaks: once any `bob` node is reached, Alice never speaks again. -/
@[expose] def IsOneWay : Protocol X Y Z → Prop
  | .output _ => True
  | .alice _ p₀ p₁ => p₀.IsOneWay ∧ p₁.IsOneWay
  | .bob _ p₀ p₁ => p₀.NoAlice ∧ p₁.NoAlice

/-- Maximum number of Alice bits sent along any branch of a protocol before reaching a `bob` or
`output` node. On every one-way protocol (`p.IsOneWay`), this coincides with `Protocol.aliceBits`
from `Asymmetric.lean` (`aliceDepth_eq_aliceBits`). -/
@[expose] def aliceDepth : Protocol X Y Z → ℕ
  | .output _ => 0
  | .alice _ p₀ p₁ => max p₀.aliceDepth p₁.aliceDepth + 1
  | .bob _ _ _ => 0

private theorem aliceBits_eq_zero_of_noAlice :
    ∀ {p : Protocol X Y Z}, p.NoAlice → p.aliceBits = 0
  | .output _, _ => rfl
  | .alice _ _ _, h => False.elim h
  | .bob _ p₀ p₁, h => by
    simp only [aliceBits_bob, aliceBits_eq_zero_of_noAlice h.1, aliceBits_eq_zero_of_noAlice h.2,
      max_self]

/-- On every one-way deterministic protocol, `aliceDepth` agrees with `Protocol.aliceBits`. -/
theorem aliceDepth_eq_aliceBits :
    ∀ {p : Protocol X Y Z}, p.IsOneWay → p.aliceDepth = p.aliceBits
  | .output _, _ => rfl
  | .alice _ p₀ p₁, h => by
    simp only [aliceDepth, aliceBits_alice, aliceDepth_eq_aliceBits h.1,
      aliceDepth_eq_aliceBits h.2]
  | .bob _ p₀ p₁, h => by
    simp only [aliceDepth, aliceBits_bob, aliceBits_eq_zero_of_noAlice h.1,
      aliceBits_eq_zero_of_noAlice h.2, max_self]

theorem aliceDepth_le_depth : ∀ p : Protocol X Y Z, p.aliceDepth ≤ p.depth
  | .output _ => Nat.zero_le _
  | .alice _ p₀ p₁ => by
    simp only [aliceDepth, depth]
    have h₀ := aliceDepth_le_depth p₀
    have h₁ := aliceDepth_le_depth p₁
    omega
  | .bob _ _ _ => Nat.zero_le _

/-- In a `NoAlice` protocol, the output does not depend on Alice's input `x`. -/
@[expose] def runNoAlice : (p : Protocol X Y Z) → p.NoAlice → Y → Z
  | .output z, _, _ => z
  | .alice _ _ _, h, _ => False.elim h
  | .bob send p₀ p₁, h, y => cond (send y) (runNoAlice p₁ h.2 y) (runNoAlice p₀ h.1 y)

private theorem runNoAlice_eq_run :
    ∀ (p : Protocol X Y Z) (h : p.NoAlice) (x : X) (y : Y), runNoAlice p h y = p.run x y
  | .output _, _, _, _ => rfl
  | .alice _ _ _, h, _, _ => False.elim h
  | .bob send p₀ p₁, h, x, y => by
    simp only [runNoAlice, run]
    cases send y
    · exact runNoAlice_eq_run p₀ h.1 x y
    · exact runNoAlice_eq_run p₁ h.2 x y

/-- Pad a one-way protocol to `d'` bits (`P.bits ≤ d'`) without changing its behavior. -/
@[expose] def padOneWay (P : OneWayProtocol X Y Z) (d' : ℕ) (hd : P.bits ≤ d') :
    OneWayProtocol X Y Z where
  bits := d'
  send x i := if hi : i.val < P.bits then P.send x ⟨i.val, hi⟩ else false
  decide m y := P.decide (fun i => m ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) y

private theorem padOneWay_run (P : OneWayProtocol X Y Z) (d' : ℕ) (hd : P.bits ≤ d')
    (x : X) (y : Y) : (padOneWay P d' hd).run x y = P.run x y := by
  dsimp only [padOneWay, OneWayProtocol.run]
  congr 1
  funext i
  exact dite_eq_left i.isLt

/-- Compile any one-way deterministic `Protocol` into a `OneWayProtocol` of cost `p.aliceDepth`. -/
@[expose] def toOneWay : (p : Protocol X Y Z) → p.IsOneWay → OneWayProtocol X Y Z
  | .output z, _ => ⟨0, fun _ => Fin.elim0, fun _ _ => z⟩
  | .bob send p₀ p₁, h =>
    ⟨0, fun _ => Fin.elim0, fun _ y => cond (send y) (runNoAlice p₁ h.2 y) (runNoAlice p₀ h.1 y)⟩
  | .alice send p₀ p₁, h =>
    let q₀ := toOneWay p₀ h.1
    let q₁ := toOneWay p₁ h.2
    let d := max q₀.bits q₁.bits
    let r₀ := padOneWay q₀ d (le_max_left q₀.bits q₁.bits)
    let r₁ := padOneWay q₁ d (le_max_right q₀.bits q₁.bits)
    ⟨d + 1,
     fun x => Fin.cons (send x) (cond (send x) (r₁.send x) (r₀.send x)),
     fun m y => cond (m 0) (r₁.decide (Fin.tail m) y) (r₀.decide (Fin.tail m) y)⟩

@[simp] theorem bits_toOneWay :
    ∀ (p : Protocol X Y Z) (h : p.IsOneWay), (p.toOneWay h).bits = p.aliceDepth
  | .output _, _ => rfl
  | .bob _ _ _, _ => rfl
  | .alice _ p₀ p₁, h => by
    simp only [toOneWay, aliceDepth, bits_toOneWay p₀ h.1, bits_toOneWay p₁ h.2]

theorem bits_toOneWay_le (p : Protocol X Y Z) (h : p.IsOneWay) :
    (p.toOneWay h).bits ≤ p.depth := by
  rw [bits_toOneWay]
  exact aliceDepth_le_depth p

@[simp] theorem run_toOneWay :
    ∀ (p : Protocol X Y Z) (h : p.IsOneWay) (x : X) (y : Y), (p.toOneWay h).run x y = p.run x y
  | .output _, _, _, _ => rfl
  | .bob send p₀ p₁, h, x, y => by
    simp only [toOneWay, OneWayProtocol.run, run]
    cases send y
    · exact runNoAlice_eq_run p₀ h.1 x y
    · exact runNoAlice_eq_run p₁ h.2 x y
  | .alice send p₀ p₁, h, x, y => by
    simp only [toOneWay, OneWayProtocol.run, run, Fin.cons_zero, Fin.tail_cons]
    cases send x
    · simp only [Bool.cond_false]
      exact (padOneWay_run (p₀.toOneWay h.1) _ _ x y).trans (run_toOneWay p₀ h.1 x y)
    · simp only [Bool.cond_true]
      exact (padOneWay_run (p₁.toOneWay h.2) _ _ x y).trans (run_toOneWay p₁ h.2 x y)

/-- Every deterministic protocol has at least one leaf output. -/
@[expose] def defaultOutput : Protocol X Y Z → Z
  | .output z => z
  | .alice _ p₀ _ => p₀.defaultOutput
  | .bob _ p₀ _ => p₀.defaultOutput

/-- Totalized compilation of a protocol to `OneWayProtocol`, agreeing with `toOneWay` whenever
`p.IsOneWay`. -/
@[expose] noncomputable def toOneWayTotal (p : Protocol X Y Z) : OneWayProtocol X Y Z :=
  open Classical in
  if hp : p.IsOneWay then p.toOneWay hp
  else ⟨0, fun _ => Fin.elim0, fun _ _ => p.defaultOutput⟩

end Protocol

namespace PublicCoin

variable {X Y Z : Type*}

/-- A canonical `Communication.PublicCoin` protocol is **one-way** when every deterministic
protocol in its support is `Protocol.IsOneWay`. -/
@[expose] def IsOneWay (μ : PublicCoin X Y Z) : Prop :=
  ∀ p ∈ μ.support, p.IsOneWay

/-- Compile a one-way `Communication.PublicCoin` protocol into a `OneWayPublicCoin` protocol. -/
@[expose] noncomputable def toOneWay (μ : PublicCoin X Y Z) : OneWayPublicCoin X Y Z :=
  μ.map Protocol.toOneWayTotal

/-- A one-way `Communication.PublicCoin` protocol has the same error probability after compiling to
`OneWayPublicCoin`. -/
theorem toOneWay_errorProb {μ : PublicCoin X Y Z} (h : μ.IsOneWay) (R : X → Y → Z → Prop)
    (x : X) (y : Y) :
    μ.toOneWay.errorProb R x y = μ.errorProb R x y := by
  classical
  simp only [OneWayPublicCoin.errorProb, RandomizedCost.errorProb, PublicCoin.errorProb,
    OneWayProtocol.randomizedCost, PMF.errorProb, toOneWay, PMF.toOuterMeasure_map_apply]
  congr 1
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_congr fun p => ?_
  by_cases hp : p ∈ μ.support
  · have h1 : p.toOneWayTotal = p.toOneWay (h p hp) := by
      simp only [Protocol.toOneWayTotal, dite_eq_left (h p hp)]
    have hiff : ¬R x y (p.toOneWayTotal.run x y) ↔ ¬R x y (p.run x y) := by
      rw [h1, Protocol.run_toOneWay]
    by_cases herr : ¬R x y (p.run x y)
    · rw [Set.indicator_of_mem (hiff.mpr herr), Set.indicator_of_mem herr]
    · rw [Set.indicator_of_notMem (mt hiff.mp herr), Set.indicator_of_notMem herr]
  · have hzero : μ p = 0 := by simpa [PMF.mem_support_iff] using hp
    simp only [Set.indicator_apply, hzero, ite_self]

/-- Compiling a one-way `Communication.PublicCoin` protocol preserves `Solves` on any subset
`S ⊆ A × B`. -/
theorem toOneWay_solves {μ : PublicCoin X Y Z} {ε : ℝ} {R : X → Y → Z → Prop}
    {A : Set X} {B : Set Y} {S : Set (X × Y)} (h : μ.IsOneWay) (hS : S ⊆ A ×ˢ B)
    (hsol : μ.Solves ε R A B) :
    μ.toOneWay.Solves ε R S := by
  intro q hq
  rcases hS hq with ⟨hx, hy⟩
  change μ.toOneWay.errorProb R q.fst q.snd ≤ ε
  rw [toOneWay_errorProb h R q.fst q.snd]
  exact hsol q.fst hx q.snd hy

/-- Compiling a one-way `Communication.PublicCoin` protocol preserves its exact worst-case
Alice-to-Bob bit cost (`PMF.maxCost Protocol.aliceBits μ`). -/
theorem toOneWay_cost {μ : PublicCoin X Y Z} (h : μ.IsOneWay) :
    μ.toOneWay.cost = PMF.maxCost Protocol.aliceBits μ := by
  classical
  refine le_antisymm ?_ ?_
  · refine PMF.maxCost_map_le OneWayProtocol.bits Protocol.aliceBits Protocol.toOneWayTotal μ
      fun p hp => ?_
    have h1 : p.toOneWayTotal = p.toOneWay (h p hp) := by
      simp only [Protocol.toOneWayTotal, dite_eq_left (h p hp)]
    rw [h1, Protocol.bits_toOneWay, Protocol.aliceDepth_eq_aliceBits (h p hp)]
  · rw [PMF.maxCost_le_iff]
    intro p hp
    have hP : p.toOneWayTotal ∈ μ.toOneWay.support :=
      (PMF.mem_support_map_iff Protocol.toOneWayTotal μ p.toOneWayTotal).2 ⟨p, hp, rfl⟩
    have h1 : p.toOneWayTotal = p.toOneWay (h p hp) := by
      simp only [Protocol.toOneWayTotal, dite_eq_left (h p hp)]
    have hbits : p.aliceBits = p.toOneWayTotal.bits := by
      rw [h1, Protocol.bits_toOneWay, Protocol.aliceDepth_eq_aliceBits (h p hp)]
    rw [hbits]
    exact PMF.le_maxCost hP

/-- Compiling a one-way `Communication.PublicCoin` protocol does not increase its worst-case cost
beyond `μ.depth`. -/
theorem toOneWay_cost_le {μ : PublicCoin X Y Z} (h : μ.IsOneWay) :
    μ.toOneWay.cost ≤ μ.depth := by
  rw [toOneWay_cost h]
  exact PMF.maxCost_le_iff.mpr fun p hp =>
    (Nat.cast_le.mpr p.aliceBits_le_depth).trans (PMF.le_maxCost hp)

end PublicCoin

end Cslib.Communication
