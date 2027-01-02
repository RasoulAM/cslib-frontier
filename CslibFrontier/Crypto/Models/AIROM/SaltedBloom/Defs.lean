/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.Core
import CslibFrontier.Foundations.Data.BitString.Basic -- shake: keep (BitString.card)
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Salted Random-Oracle Bloom Filter Definitions

This module defines a salted `k`-hash, `m`-bit Bloom filter over a random oracle
`H : Salt x Fin k x X -> Fin m` storing a finite set `D : Finset X`, its adversarial
false-positive experiment (`saltedBloomExp`) and `AI-ROM` game (`saltedBloomGame`), and the
zero-query preprocessing adversary (`unsaltedBloomAdversary`) for the unsalted case
`Salt = Unit`.

## Main definitions

* `Cslib.Crypto.AIROM.SaltedBloom.bloomBits`: bit positions in `Fin m` set by inserting `D` under
  salt `a`.
* `Cslib.Crypto.AIROM.SaltedBloom.bloomAccepts`: whether all `k` probes of `x` hit `bloomBits`.
* `Cslib.Crypto.AIROM.SaltedBloom.bloomCheck`: oracle check running an adversary program and
  accepting iff it outputs a non-member accepted by the Bloom filter.
* `Cslib.Crypto.AIROM.SaltedBloom.saltedBloomExp`,
  `Cslib.Crypto.AIROM.SaltedBloom.saltedBloomGame`: the salted false-positive experiment and its
  `AI-ROM` game.
* `Cslib.Crypto.AIROM.SaltedBloom.unsaltedBloomAdversary`: zero-query preprocessing adversary
  storing one accepted false positive when `|X| <= 2 ^ S`.

## Main results

* `Cslib.Crypto.AIROM.SaltedBloom.bloomAccepts_of_mem`: completeness (zero false negatives).
* `Cslib.Crypto.AIROM.SaltedBloom.bloomBits_card_le`,
  `Cslib.Crypto.AIROM.SaltedBloom.bloomBits_card_div_le_min`: deterministic Bloom density bounds.
* `Cslib.Crypto.AIROM.SaltedBloom.isQueryBounded_saltedBloomExp`: query bound
  `T + (D.card + 1) * k`.
* `Cslib.Crypto.AIROM.SaltedBloom.isQueryBounded_unsaltedBloomAdversary`: zero-query bound for the
  unsalted adversary.
-/

public section

namespace Cslib.Crypto.AIROM.SaltedBloom

open Cslib.ProbOracleComp
open scoped Probability

/-- The set of bit positions in `Fin m` set to `1` when inserting `D` under salt `a`. -/
@[expose] def bloomBits {Salt X : Type} {k m : ℕ}
    (H : Salt × Fin k × X → Fin m) (a : Salt) (D : Finset X) : Finset (Fin m) :=
  D.biUnion fun y => Finset.univ.image fun j : Fin k => H (a, j, y)

/-- Whether element `x` is accepted by the salted Bloom filter for `D` under salt `a`. -/
@[expose] def bloomAccepts {Salt X : Type} {k m : ℕ}
    (H : Salt × Fin k × X → Fin m) (a : Salt) (D : Finset X) (x : X) : Prop :=
  ∀ i : Fin k, H (a, i, x) ∈ bloomBits H a D

instance {Salt X : Type} {k m : ℕ}
    (H : Salt × Fin k × X → Fin m) (a : Salt) (D : Finset X) (x : X) :
    Decidable (bloomAccepts H a D x) := by
  unfold bloomAccepts
  infer_instance

/-- Completeness: every inserted element `x in D` is accepted by the Bloom filter. -/
theorem bloomAccepts_of_mem {Salt X : Type} {k m : ℕ}
    (H : Salt × Fin k × X → Fin m) (a : Salt) {D : Finset X} {x : X} (hx : x ∈ D) :
    bloomAccepts H a D x :=
  fun i => Finset.mem_biUnion.mpr
    ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

/-- At most `D.card * k` bit positions are set after inserting `D`. -/
theorem bloomBits_card_le {Salt X : Type} {k m : ℕ}
    (H : Salt × Fin k × X → Fin m) (a : Salt) (D : Finset X) :
    (bloomBits H a D).card ≤ D.card * k := by
  calc (bloomBits H a D).card
      ≤ ∑ y ∈ D, (Finset.univ.image fun j : Fin k => H (a, j, y)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ D, k := by
        refine Finset.sum_le_sum fun _ _ => ?_
        simpa using Finset.card_image_le (f := fun j : Fin k => H (a, j, _)) (s := Finset.univ)
    _ = D.card * k := by
        simp [Finset.sum_const]

/-- The fraction of set bits in a Bloom filter array is at most `min 1 (D.card * k / m)`. -/
theorem bloomBits_card_div_le_min {Salt X : Type} {k m : ℕ}
    (H : Salt × Fin k × X → Fin m) (a : Salt) (D : Finset X) :
    ((bloomBits H a D).card : ℝ) / (m : ℝ) ≤ min 1 (((D.card * k : ℕ) : ℝ) / (m : ℝ)) := by
  refine le_min ?_ ?_
  · refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg m)
    have hcard : (bloomBits H a D).card ≤ m := by
      simpa using Finset.card_le_univ (bloomBits H a D)
    exact_mod_cast hcard
  · exact div_le_div_of_nonneg_right (by exact_mod_cast bloomBits_card_le H a D)
      (Nat.cast_nonneg m)

/-- Ordered list of oracle queries computing the Bloom filter bits of `D` under salt `a`. -/
@[expose] noncomputable def bloomQueries {Salt X : Type} (k : ℕ) (a : Salt) (D : Finset X) :
    List (Salt × Fin k × X) :=
  D.toList.flatMap fun y => (List.finRange k).map fun j => (a, j, y)

/-- `bloomQueries k a D` has length `D.card * k`. -/
@[simp]
theorem length_bloomQueries {Salt X : Type} (k : ℕ) (a : Salt) (D : Finset X) :
    (bloomQueries k a D).length = D.card * k := by
  simp [bloomQueries, List.length_flatMap]

/-- Membership in `(bloomQueries k a D).map H` agrees with membership in `bloomBits H a D`. -/
@[simp]
theorem mem_map_bloomQueries_iff {Salt X : Type} {k m : ℕ}
    (H : Salt × Fin k × X → Fin m) (a : Salt) (D : Finset X) (b : Fin m) :
    b ∈ (bloomQueries k a D).map H ↔ b ∈ bloomBits H a D := by
  simp only [bloomQueries, bloomBits, List.map_flatMap, List.map_map, List.mem_flatMap,
    Finset.mem_toList, List.mem_map, List.mem_finRange, true_and, Function.comp_def,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ]

/-- Ordered list of the `k` hash-probe oracle queries for element `x` under salt `a`. -/
@[expose] def probeQueries {Salt X : Type} (k : ℕ) (a : Salt) (x : X) :
    List (Salt × Fin k × X) :=
  (List.finRange k).map fun i => (a, i, x)

/-- `probeQueries k a x` has length `k`. -/
@[simp]
theorem length_probeQueries {Salt X : Type} (k : ℕ) (a : Salt) (x : X) :
    (probeQueries k a x).length = k := by
  simp [probeQueries]

/-- False-positive check under salt `a` for inserted set `D`: run `p` to obtain `x`, query all
insertion probes of `D` and all `k` probes of `x`, and accept iff `x not in D` and every probe hits
the resulting Bloom filter bits. -/
@[expose] noncomputable def bloomCheck {Salt X : Type} {k m : ℕ} [DecidableEq X]
    (a : Salt) (D : Finset X)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X) :
    ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) Bool := do
  let x ← p
  let bits ← (bloomQueries k a D).mapM ProbOracleComp.query
  let probes ← (probeQueries k a x).mapM ProbOracleComp.query
  return decide (x ∉ D ∧ ∀ b ∈ probes, b ∈ bits)

/-- Running `bloomCheck` against a static oracle `H` checks `x not in D` and
`bloomAccepts H a D x`. -/
theorem run_bloomCheck {Salt X : Type} {k m : ℕ} [DecidableEq X]
    (H : Salt × Fin k × X → Fin m) (a : Salt) (D : Finset X)
    (p : ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X) :
    (bloomCheck a D p).run (fun q => pure (H q)) =
      (p.run fun q => pure (H q)) >>= fun x => pure (decide (x ∉ D ∧ bloomAccepts H a D x)) := by
  unfold bloomCheck
  simp only [run_bind, run_mapM_query, run_pure, pure_bind]
  refine congrArg (_ >>= ·) (funext fun x => ?_)
  congr 1
  exact decide_eq_decide.mpr (by simp [bloomAccepts, probeQueries])

/-- Salted Bloom filter adversarial false-positive experiment: sample a uniform salt `a`, run
`B a`, and accept iff it outputs a false positive for `D` under salt `a`. -/
@[expose] noncomputable def saltedBloomExp {Salt X : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq X] (k m : ℕ) (D : Finset X)
    (B : Salt → ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X) :
    ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) Bool := do
  let a ← ProbOracleComp.sample ($ᵗ Salt)
  bloomCheck a D (B a)

/-- The `AI-ROM` salted Bloom filter false-positive game. -/
@[expose] noncomputable def saltedBloomGame {Salt X : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq Salt] [Fintype X] [DecidableEq X] (k m : ℕ) [Nonempty (Fin m)]
    (D : Finset X) {S : ℕ} (A : AIROMAdversary (Salt × Fin k × X) (Fin m) S Salt X) : Game :=
  airomGame (saltedBloomExp k m D) A

/-- `saltedBloomExp k m D` turns a `T`-query adversary into a `(T + (D.card + 1) * k)`-query
experiment. -/
theorem isQueryBounded_saltedBloomExp {Salt X : Type} [Fintype Salt] [Nonempty Salt]
    [DecidableEq X] {k m T : ℕ} (D : Finset X)
    {B : Salt → ProbOracleComp (fun _ : Salt × Fin k × X => Fin m) X}
    (hB : ∀ a, (B a).IsQueryBounded T) :
    (saltedBloomExp k m D B).IsQueryBounded (T + (D.card + 1) * k) := by
  unfold saltedBloomExp bloomCheck
  have heq : 0 + (T + (D.card * k + (k + 0))) = T + (D.card + 1) * k := by
    rw [Nat.succ_mul]
    omega
  refine ((IsQueryBounded.sample ($ᵗ Salt)).bind fun a =>
    (hB a).bind fun x =>
      ((OracleComp.IsCostBounded.mapM (n := 1) fun q _ => IsQueryBounded.query q).mono
        (by simp)).bind fun _ =>
        ((OracleComp.IsCostBounded.mapM (n := 1) fun q _ => IsQueryBounded.query q).mono
          (by simp)).bind fun _ =>
          .pure _ 0).mono heq.le

/-- Zero-query unsalted Bloom filter adversary (`Salt = Unit`): when `|X| <= 2 ^ S`, offline
preprocessing stores an accepted non-member `x not in D` (when one exists), and the online stage
outputs it with zero oracle queries. -/
@[expose] noncomputable def unsaltedBloomAdversary {X : Type} [Fintype X] [Nonempty X]
    {k m S : ℕ} (D : Finset X) (hS : Fintype.card X ≤ 2 ^ S) :
    AIROMAdversary (Unit × Fin k × X) (Fin m) S Unit X :=
  open scoped Classical in
  let hcard : Fintype.card X ≤ Fintype.card (BitString S) := by
    simpa [BitString.card] using hS
  let emb : X ↪ BitString S := Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  let pick (H : Unit × Fin k × X → Fin m) : X :=
    if h : ∃ x : X, x ∉ D ∧ bloomAccepts H () D x then Classical.choose h
    else Classical.arbitrary X
  { preprocess := fun H => emb (pick H)
    online := fun σ _ => pure (Function.invFun emb σ) }

/-- `unsaltedBloomAdversary` makes zero oracle queries on every advice string and challenge. -/
theorem isQueryBounded_unsaltedBloomAdversary {X : Type} [Fintype X] [Nonempty X]
    {k m S : ℕ} (D : Finset X) (hS : Fintype.card X ≤ 2 ^ S) :
    (unsaltedBloomAdversary (k := k) (m := m) D hS).IsQueryBounded 0 :=
  AIROMAdversary.isQueryBounded_of_forall fun _ _ => .pure _ 0

end Cslib.Crypto.AIROM.SaltedBloom
