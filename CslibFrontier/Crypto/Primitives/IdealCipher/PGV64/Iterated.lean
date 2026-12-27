/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.IdealCipher.PGV64.Basic

import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Latch
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Fixed-IV collision and preimage resistance of iterated PGV hashing

[BlackRogawayShrimpton2002] (Section 4, Theorem 4.1, p. 10; Section 6, Theorem 6.4, p. 12) show
that the 8 group-2 PGV schemes, although not collision resistant as compression functions, give an
iterated hash `H(m₁ ⋯ mₗ) = f(⋯ f(h₀, m₁) ⋯, mₗ)` that is collision resistant from a fixed
initial value `h₀` in the ideal-cipher model, with a birthday-type preimage bound (for nonempty
output messages `M ≠ []`; unlike [BlackRogawayShrimpton2002] Definition 2.3, empty messages are
excluded from `pgvMDPreimageGame` and `pgvMDInversionGame`). We prove both for every scheme whose
key argument is `m` or `w` and whose key and input arguments are distinct elements of
`{h, m, w}` (the 8 group-2 schemes and 8 of the group-1 schemes), over any finite additive
commutative group of blocks.

## Proof outline

Coins are fixed (`ProbOracleComp.fixCoins`) and the evaluation of the output messages is appended
as forward queries. The ideal cipher is switched to the forgetful lazy sampler
(`Cslib.IdealCipher.abs_sub_uniformPerm_forgetful_le`), which is then extended by a flag raised
when a freshly sampled value hits the finite set of values already recorded (`valSet`): the digest
of a fresh forward answer, or the chaining value of a fresh inverse answer. Each query raises the
flag with probability at most `(|T| + 2 · #cache + 1) / |B|`, giving a birthday bound
(`Cslib.OracleComp.toOuterMeasure_bad_le`). While the flag is down, the cache satisfies a walk
invariant: walks from `h₀` through cached calls with equal endpoints are equal (an inverse answer
is never reachable from `h₀`, and a forward answer extends a unique walk to a fresh endpoint), so
the appended evaluation cannot exhibit a collision or a preimage.

## Main results

* `pgvMD_collision_le_of_keyArg`, `pgvGroup2_fixedIV_collision_le`: fixed-IV collision
  resistance, `(C(n, 2) + 2n(n + 1)) / |B|` with `n = Q + 2L`.
* `pgvMD_preimage_le_of_keyArg`, `pgvGroup2_fixedIV_preimage_le`,
  `pgvGroup2_fixedIV_inversion_le`: fixed-IV preimage (inversion) resistance for nonempty messages
  `M ≠ []`, `(C(n, 2) + n(2n + 3)) / |B|` with `n = Q + L`.

## References

* [J. Black, P. Rogaway, and T. Shrimpton, *Black-Box Analysis of the Block-Cipher-Based
  Hash-Function Constructions from PGV*][BlackRogawayShrimpton2002], CRYPTO 2002, pp. 320–335
  (full version, May 31, 2002, Section 4, Theorem 4.1, p. 10, and Section 6, Theorem 6.4, p. 12).
* [J. Black, P. Rogaway, T. Shrimpton, and M. Stam, *An Analysis of the Blockcipher-Based Hash
  Functions from PGV*][BlackRogawayShrimptonStam2010], J. Cryptology 23(4), pp. 519–545, 2010.
-/

public section

namespace Cslib.IdealCipher

open Cslib Cslib.OracleComp Cslib.RandomPermutation Cslib.Probability
open scoped ENNReal

variable {B : Type} [AddCommGroup B] [DecidableEq B]

/-! ### Walks through a forgetful ideal-cipher cache -/

section Walk

variable (v₀ : B) (s : PGVScheme)

/-- The chaining value of the cached cipher call with key `k` and input `x`. -/
private def entU (k x : B) : B := (s.decode k x).1

/-- The digest of the cached cipher call `E_k(x) = y`. -/
private def entD (k x y : B) : B :=
  y + s.maskArg.eval v₀ (s.decode k x).1 (s.decode k x).2

/-- Follow the iterated hash of `M` from `h` through the cached cipher calls of `st`. -/
private def walk (st : B → Cache B) : B → List B → Option B
  | h, [] => some h
  | h, m :: M =>
    match (st (s.keyArg.eval v₀ h m)).lookup (s.inputArg.eval v₀ h m) with
    | some y => walk st (y + s.maskArg.eval v₀ h m) M
    | none => none

/-- Every cached forward answer of `st` is still cached in `st'`. -/
private def Ext (st st' : B → Cache B) : Prop :=
  ∀ k x y, (st k).lookup x = some y → (st' k).lookup x = some y

/-- The values `T` together with the chaining value and digest of every cached call. -/
private def valSet (T : Finset B) (st : B → Cache B) [Fintype B] : Finset B :=
  T ∪ Finset.univ.biUnion fun k =>
    (st k).toFinset.biUnion fun e => {entU s k e.1, entD v₀ s k e.1 e.2}

/-- The walk invariant: walks from `h₀` with equal endpoints are equal, and no nonempty walk from
`h₀` ends in `T`. -/
private def WalkInv (h₀ : B) (T : Finset B) (st : B → Cache B) : Prop :=
  (∀ M M' z, walk v₀ s st h₀ M = some z → walk v₀ s st h₀ M' = some z → M = M') ∧
    ∀ M z, walk v₀ s st h₀ M = some z → z ∈ T → M = []

variable {v₀ s}

private theorem walk_cons {st : B → Cache B} {h m z : B} {M : List B} :
    walk v₀ s st h (m :: M) = some z ↔ ∃ y,
      (st (s.keyArg.eval v₀ h m)).lookup (s.inputArg.eval v₀ h m) = some y ∧
        walk v₀ s st (y + s.maskArg.eval v₀ h m) M = some z := by
  cases hl : (st (s.keyArg.eval v₀ h m)).lookup (s.inputArg.eval v₀ h m) <;> simp [walk, hl]

private theorem walk_ext {st st' : B → Cache B} (hext : Ext st st') {h z : B} {M : List B}
    (hw : walk v₀ s st h M = some z) : walk v₀ s st' h M = some z := by
  induction M generalizing h with
  | nil => exact hw
  | cons m M ih =>
    obtain ⟨y, hy, hw⟩ := walk_cons.mp hw
    exact walk_cons.mpr ⟨y, hext _ _ _ hy, ih hw⟩

/-- The endpoint of a walk is its start or the digest of a cached call. -/
private theorem walk_endpoint (hs : s.IsDecodable) {st : B → Cache B} {h z : B} {M : List B}
    (hw : walk v₀ s st h M = some z) :
    (M = [] ∧ z = h) ∨ ∃ k x y, (x, y) ∈ st k ∧ z = entD v₀ s k x y := by
  induction M generalizing h with
  | nil => exact Or.inl ⟨rfl, (Option.some.inj hw).symm⟩
  | cons m M ih =>
    obtain ⟨y, hy, hw⟩ := walk_cons.mp hw
    rcases ih hw with ⟨rfl, rfl⟩ | hent
    · refine Or.inr ⟨_, _, y, mem_of_lookup_eq_some hy, ?_⟩
      simp [entD, PGVScheme.decode_eval_eq hs]
    · exact Or.inr hent

omit [AddCommGroup B] in
private theorem lookup_update_of_ne {st : B → Cache B} {k₀ x₀ y₀ k x : B}
    (h : ¬(k = k₀ ∧ x = x₀)) :
    (Function.update st k₀ ((x₀, y₀) :: st k₀) k).lookup x = (st k).lookup x := by
  by_cases hk : k = k₀
  · subst hk
    have hx : (x == x₀) = false := beq_false_of_ne fun hx => h ⟨rfl, hx⟩
    simp [List.lookup_cons, hx]
  · simp [Function.update_of_ne hk]

omit [AddCommGroup B] in
private theorem mem_update {st : B → Cache B} {k₀ k x y : B} {e : B × B}
    (h : (x, y) ∈ Function.update st k₀ (e :: st k₀) k) :
    (k = k₀ ∧ (x, y) = e) ∨ (x, y) ∈ st k := by
  by_cases hk : k = k₀
  · subst hk
    simpa using h
  · exact Or.inr (by simpa [Function.update_of_ne hk] using h)

omit [AddCommGroup B] in
private theorem ext_update {st : B → Cache B} {k₀ x₀ y₀ : B} (hnone : (st k₀).lookup x₀ = none) :
    Ext st (Function.update st k₀ ((x₀, y₀) :: st k₀)) := by
  intro k x y hy
  rw [lookup_update_of_ne]
  · exact hy
  · rintro ⟨rfl, rfl⟩
    simp [hnone] at hy

/-- Decomposition of a walk after a new cached call `(x₀, y₀)` with key `k₀`: either it is an old
walk, or it reaches the new call's chaining value by an old walk and then uses the new call. -/
private theorem walk_update (hs : s.IsDecodable) {st : B → Cache B} {k₀ x₀ y₀ : B} {h z : B}
    {M : List B}
    (hw : walk v₀ s (Function.update st k₀ ((x₀, y₀) :: st k₀)) h M = some z) :
    walk v₀ s st h M = some z ∨ ∃ M₁ M₂, M = M₁ ++ (s.decode k₀ x₀).2 :: M₂ ∧
      walk v₀ s st h M₁ = some (entU s k₀ x₀) ∧
      walk v₀ s (Function.update st k₀ ((x₀, y₀) :: st k₀)) (entD v₀ s k₀ x₀ y₀) M₂ = some z := by
  induction M generalizing h with
  | nil => exact Or.inl hw
  | cons m M ih =>
    obtain ⟨y, hy, hw⟩ := walk_cons.mp hw
    by_cases hkx : s.keyArg.eval v₀ h m = k₀ ∧ s.inputArg.eval v₀ h m = x₀
    · obtain ⟨hk, hx⟩ := hkx
      have hdec : s.decode k₀ x₀ = (h, m) := by
        rw [← hk, ← hx, PGVScheme.decode_eval_eq hs]
      rw [hk, hx] at hy
      simp only [Function.update_self, List.lookup_cons_self, Option.some.injEq] at hy
      subst hy
      refine Or.inr ⟨[], M, by simp [hdec], by simp [walk, entU, hdec], ?_⟩
      simpa [entD, hdec] using hw
    · rw [lookup_update_of_ne hkx] at hy
      rcases ih hw with hw' | ⟨M₁, M₂, rfl, h₁, h₂⟩
      · exact Or.inl (walk_cons.mpr ⟨y, hy, hw'⟩)
      · exact Or.inr ⟨m :: M₁, M₂, rfl, walk_cons.mpr ⟨y, hy, h₁⟩, h₂⟩

/-- A walk from a value that is no cached call's chaining value is empty. -/
private theorem walk_dead (hs : s.IsDecodable) {st : B → Cache B} {d z : B} {M : List B}
    (hdead : ∀ k x y, (x, y) ∈ st k → entU s k x ≠ d) (hw : walk v₀ s st d M = some z) :
    M = [] ∧ z = d := by
  cases M with
  | nil => exact ⟨rfl, (Option.some.inj hw).symm⟩
  | cons m M =>
    obtain ⟨y, hy, -⟩ := walk_cons.mp hw
    exact absurd (by simp [entU, PGVScheme.decode_eval_eq hs])
      (hdead _ _ _ (mem_of_lookup_eq_some hy))

variable [Fintype B]

private theorem mem_valSet_of_mem {T : Finset B} {st : B → Cache B} {k x y : B}
    (h : (x, y) ∈ st k) :
    entU s k x ∈ valSet v₀ s T st ∧ entD v₀ s k x y ∈ valSet v₀ s T st := by
  constructor <;>
  · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, ?_⟩)
    exact Finset.mem_biUnion.mpr ⟨(x, y), List.mem_toFinset.mpr h, by simp⟩

private theorem walk_mem_valSet (hs : s.IsDecodable) {h₀ : B} {T : Finset B} (hT : h₀ ∈ T)
    {st : B → Cache B} {z : B} {M : List B} (hw : walk v₀ s st h₀ M = some z) :
    z ∈ valSet v₀ s T st := by
  rcases walk_endpoint hs hw with ⟨-, rfl⟩ | ⟨k, x, y, hmem, rfl⟩
  · exact Finset.mem_union_left _ hT
  · exact (mem_valSet_of_mem hmem).2

/-- A good forward step (fresh digest outside `valSet` and different from its chaining value)
preserves the walk invariant. -/
private theorem walkInv_update_forward (hs : s.IsDecodable) {h₀ : B} {T : Finset B}
    (hT : h₀ ∈ T) {st : B → Cache B} (hinv : WalkInv v₀ s h₀ T st) {k₀ x₀ y₀ : B}
    (hfresh : entD v₀ s k₀ x₀ y₀ ∉ valSet v₀ s T st)
    (hloop : entD v₀ s k₀ x₀ y₀ ≠ entU s k₀ x₀) :
    WalkInv v₀ s h₀ T (Function.update st k₀ ((x₀, y₀) :: st k₀)) := by
  have hdead : ∀ k x y, (x, y) ∈ Function.update st k₀ ((x₀, y₀) :: st k₀) k →
      entU s k x ≠ entD v₀ s k₀ x₀ y₀ := by
    intro k x y hmem
    rcases mem_update hmem with ⟨rfl, he⟩ | hmem
    · cases he
      exact hloop.symm
    · exact fun h => hfresh (h ▸ (mem_valSet_of_mem hmem).1)
  have hold : ∀ {M z}, walk v₀ s st h₀ M = some z → z ≠ entD v₀ s k₀ x₀ y₀ :=
    fun hw h => hfresh (h ▸ walk_mem_valSet hs hT hw)
  refine ⟨fun M M' z hM hM' => ?_, fun M z hM hz => ?_⟩
  · rcases walk_update hs hM with hM | ⟨M₁, M₂, rfl, hM₁, hM₂⟩ <;>
      rcases walk_update hs hM' with hM' | ⟨M₁', M₂', rfl, hM₁', hM₂'⟩
    · exact hinv.1 _ _ _ hM hM'
    · exact absurd (walk_dead hs hdead hM₂').2 (hold hM)
    · exact absurd (walk_dead hs hdead hM₂).2 (hold hM')
    · obtain ⟨rfl, -⟩ := walk_dead hs hdead hM₂
      obtain ⟨rfl, -⟩ := walk_dead hs hdead hM₂'
      rw [hinv.1 _ _ _ hM₁ hM₁']
  · rcases walk_update hs hM with hM | ⟨M₁, M₂, rfl, -, hM₂⟩
    · exact hinv.2 _ _ hM hz
    · rw [(walk_dead hs hdead hM₂).2] at hz
      exact absurd (Finset.mem_union_left _ hz) hfresh

/-- A good inverse step (fresh chaining value outside `valSet`) preserves the walk invariant and
extends the cache. -/
private theorem walkInv_update_inverse (hs : s.IsDecodable) {h₀ : B} {T : Finset B}
    (hT : h₀ ∈ T) {st : B → Cache B} (hinv : WalkInv v₀ s h₀ T st) {k₀ x₀ y₀ : B}
    (hfresh : entU s k₀ x₀ ∉ valSet v₀ s T st) :
    (st k₀).lookup x₀ = none ∧
      WalkInv v₀ s h₀ T (Function.update st k₀ ((x₀, y₀) :: st k₀)) := by
  have hnone : (st k₀).lookup x₀ = none := by
    cases hl : (st k₀).lookup x₀ with
    | none => rfl
    | some y => exact absurd (mem_valSet_of_mem (mem_of_lookup_eq_some hl)).1 hfresh
  have hold : ∀ {M z}, walk v₀ s (Function.update st k₀ ((x₀, y₀) :: st k₀)) h₀ M = some z →
      walk v₀ s st h₀ M = some z := fun hw =>
    (walk_update hs hw).resolve_right fun ⟨_, _, _, h₁, _⟩ =>
      hfresh (walk_mem_valSet hs hT h₁)
  exact ⟨hnone, fun M M' z hM hM' => hinv.1 _ _ _ (hold hM) (hold hM'),
    fun M z hM hz => hinv.2 _ _ (hold hM) hz⟩

end Walk

/-! ### The flagged forgetful sampler -/

section Flag

variable (v₀ : B) (s : PGVScheme) (T : Finset B) [Fintype B]

/-- Whether answering `q` by `a` from the cache `st` samples a fresh value hitting `valSet`: a
forward miss whose digest lies in `valSet` or equals its own chaining value, or an inverse miss
whose chaining value lies in `valSet`. -/
private def freshHit (st : B → Cache B) (q : Query B B) (a : B) : Bool :=
  match q.2 with
  | .forward x => decide ((st q.1).lookup x = none ∧
      (entD v₀ s q.1 x a ∈ valSet v₀ s T st ∨ entD v₀ s q.1 x a = entU s q.1 x))
  | .inverse y => decide (invLookup (st q.1) y = none ∧ entU s q.1 a ∈ valSet v₀ s T st)

/-- The forgetful ideal-cipher sampler with a flag raised by `freshHit`. -/
private noncomputable abbrev flagAnswer :
    (q : Query B B) → StateT ((B → Cache B) × Bool) PMF B :=
  withLatch forgetfulAnswer fun st q a _ => freshHit v₀ s T st q a

variable {v₀ s T}

omit [AddCommGroup B] [Fintype B] in
private theorem ext_trans {st₁ st₂ st₃ : B → Cache B} (h₁ : Ext st₁ st₂) (h₂ : Ext st₂ st₃) :
    Ext st₁ st₃ := fun k x y hy => h₂ k x y (h₁ k x y hy)

/-- A step that does not raise the flag preserves the walk invariant and extends the cache. -/
private theorem flag_step_good (hs : s.IsDecodable) {h₀ : B} (hT : h₀ ∈ T) {q : Query B B}
    {st : B → Cache B} (hinv : WalkInv v₀ s h₀ T st) {x : B × (B → Cache B) × Bool}
    (hmem : x ∈ (flagAnswer v₀ s T q (st, false)).support) (hx : x.2.2 = false) :
    WalkInv v₀ s h₀ T x.2.1 ∧ Ext st x.2.1 := by
  obtain ⟨k, pq⟩ := q
  simp only [flagAnswer, withLatch_apply, PMF.monad_map_eq_map, IdealCipher.forgetfulAnswer,
    PMF.map_comp, PMF.mem_support_map_iff, Function.comp_def] at hmem
  obtain ⟨r, hr, rfl⟩ := hmem
  simp only [Bool.false_or] at hx ⊢
  cases pq with
  | forward x₀ =>
    cases hl : (st k).lookup x₀ with
    | some y =>
      rw [forgetfulAnswer_forward_of_some hl] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      simpa [Function.update_eq_self] using ⟨hinv, fun _ _ _ h => h⟩
    | none =>
      rw [forgetfulAnswer_forward_of_none hl] at hr
      obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      simp only [freshHit, hl, true_and, decide_eq_false_iff_not, not_or] at hx
      exact ⟨walkInv_update_forward hs hT hinv hx.1 hx.2, ext_update hl⟩
  | inverse y₀ =>
    cases hl : invLookup (st k) y₀ with
    | some y =>
      rw [forgetfulAnswer_inverse_of_some hl] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp hr
      simpa [Function.update_eq_self] using ⟨hinv, fun _ _ _ h => h⟩
    | none =>
      rw [forgetfulAnswer_inverse_of_none hl] at hr
      obtain ⟨x₀, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
      simp only [freshHit, hl, true_and, decide_eq_false_iff_not] at hx
      obtain ⟨hnone, hinv'⟩ := walkInv_update_inverse (y₀ := y₀) hs hT hinv hx
      exact ⟨hinv', ext_update hnone⟩

private theorem card_valSet_le (st : B → Cache B) :
    (valSet v₀ s T st).card ≤ T.card + 2 * ∑ k, (st k).length := by
  unfold valSet
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  refine Finset.card_biUnion_le.trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => Finset.card_biUnion_le.trans ?_
  refine (Finset.sum_le_sum fun e _ => Finset.card_le_two).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul_left 2 (List.toFinset_card_le _)

omit [DecidableEq B] [Fintype B] in
private theorem entU_injective (hkey : s.keyArg ≠ .h) (hs : s.IsDecodable) (k : B) :
    Function.Injective (entU s k) := by
  obtain ⟨a, b, c⟩ := s
  obtain ⟨h₁, h₂, h₃⟩ := hs
  intro x x' hxx
  cases a <;> cases b <;> simp_all [entU, PGVScheme.decode]

/-- A step from a good state raises the flag with probability at most
`(|T| + 2 · #cache + 1) / |B|`. -/
private theorem flag_step_le (hkey : s.keyArg ≠ .h) (hs : s.IsDecodable) (q : Query B B)
    (st : B → Cache B) :
    (flagAnswer v₀ s T q (st, false)).toOuterMeasure {x | x.2.2 = true} ≤
      ((T.card + 2 * ∑ k, (st k).length + 1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ := by
  classical
  obtain ⟨k, pq⟩ := q
  have hcard := card_valSet_le (v₀ := v₀) (s := s) (T := T) st
  simp only [flagAnswer, withLatch_apply, PMF.monad_map_eq_map, IdealCipher.forgetfulAnswer,
    PMF.map_comp, Function.comp_def, Bool.false_or]
  cases pq with
  | forward x =>
    cases hl : (st k).lookup x with
    | some y =>
      rw [forgetfulAnswer_forward_of_some hl]
      simp [freshHit, hl, PMF.toOuterMeasure_pure_apply]
    | none =>
      rw [forgetfulAnswer_forward_of_none hl, PMF.map_comp, PMF.toOuterMeasure_map_apply,
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
      gcongr
      refine Nat.cast_le.mpr ((Finset.card_le_card_of_injOn (fun y => entD v₀ s k x y)
        (t := insert (entU s k x) (valSet v₀ s T st)) ?_ ?_).trans ?_)
      · intro y hy
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
          Set.mem_preimage, Function.comp_def, freshHit, hl, decide_eq_true_eq] at hy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
        tauto
      · intro a _ b _ hab
        simpa [entD] using hab
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcard 1)
  | inverse y =>
    cases hl : invLookup (st k) y with
    | some x =>
      rw [forgetfulAnswer_inverse_of_some hl]
      simp [freshHit, hl, PMF.toOuterMeasure_pure_apply]
    | none =>
      rw [forgetfulAnswer_inverse_of_none hl, PMF.map_comp, PMF.toOuterMeasure_map_apply,
        Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
      gcongr
      refine Nat.cast_le.mpr ((Finset.card_le_card_of_injOn (entU s k)
        (t := valSet v₀ s T st) ?_ (entU_injective hkey hs k).injOn).trans
        (hcard.trans (Nat.le_succ _)))
      intro x hx
      simpa [freshHit, hl, Function.comp_def] using hx

/-- The flag of an `n`-query program run from empty caches is raised with probability at most
`n · ((|T| + 1) + 2n) / |B|`. -/
private theorem flag_bad_le (hkey : s.keyArg ≠ .h) (hs : s.IsDecodable) {β : Type}
    {P : OracleComp (Spec B B) β} {n : ℕ} (hn : IsQueryBounded P n) :
    ((interpret (flagAnswer v₀ s T) P).run ((fun _ => []), false)).toOuterMeasure
        {x | x.2.2 = true} ≤
      n * (((T.card + 1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ +
        n * (2 * (Fintype.card B : ℝ≥0∞)⁻¹)) := by
  have h := toOuterMeasure_bad_le (handler := flagAnswer v₀ s T) (bad := fun st => st.2 = true)
    (fun _ => 1)
    (fun st => ((T.card + 2 * ∑ k, (st.1 k).length + 1 : ℕ) : ℝ≥0∞) *
      (Fintype.card B : ℝ≥0∞)⁻¹)
    (2 * (Fintype.card B : ℝ≥0∞)⁻¹) ?_ ?_ hn hn (s := ((fun _ => []), false)) (by simp)
  · simpa using h
  · rintro q ⟨st, b⟩ hb
    simp only [Bool.not_eq_true] at hb
    subst hb
    simpa using flag_step_le hkey hs q st
  · rintro q ⟨st, b⟩ - x hx -
    have hle := IdealCipher.sum_length_le_of_mem_support_forgetfulAnswer q st (x.1, x.2.1)
      (mem_support_withLatch_iff.mp hx).1
    calc ((T.card + 2 * ∑ k, (x.2.1 k).length + 1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹
        ≤ ((T.card + 2 * ∑ k, (st k).length + 1 + 2 : ℕ) : ℝ≥0∞) *
            (Fintype.card B : ℝ≥0∞)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) zero_le
          dsimp only at hle
          omega
      _ = _ := by
        push_cast
        ring

end Flag

/-! ### Run invariants of the flagged sampler -/

section Runs

variable {v₀ : B} {s : PGVScheme} {T : Finset B} [Fintype B]

/-- Along a run with the flag down, the walk invariant holds and the cache only grows. -/
private theorem run_good (hs : s.IsDecodable) {h₀ : B} (hT : h₀ ∈ T) {β : Type}
    (P : OracleComp (Spec B B) β) {st₀ : B → Cache B} {st : (B → Cache B) × Bool}
    (hst : st.2 = false → WalkInv v₀ s h₀ T st.1 ∧ Ext st₀ st.1) :
    ∀ x ∈ ((interpret (flagAnswer v₀ s T) P).run st).support,
      x.2.2 = false → WalkInv v₀ s h₀ T x.2.1 ∧ Ext st₀ x.2.1 :=
  fun _ hx hxf => run_interpret_withLatch_invariant_of_false forgetfulAnswer _
    (fun c => WalkInv v₀ s h₀ T c ∧ Ext st₀ c)
    (fun _ _ ⟨hinv, hext⟩ _ _ hr hb =>
      let ⟨hinv', hext'⟩ := flag_step_good hs hT hinv
        (mem_support_withLatch_iff.mpr ⟨hr, hb.symm⟩) rfl
      ⟨hinv', ext_trans hext hext'⟩)
    P hst hx hxf

private theorem lookup_of_mem_forward {k x a : B} {st st' : B → Cache B}
    (h : (a, st') ∈ (forgetfulAnswer (k, PermQuery.forward x) st).support) :
    (st' k).lookup x = some a := by
  simp only [IdealCipher.forgetfulAnswer, PMF.mem_support_map_iff] at h
  obtain ⟨⟨b, c⟩, hbc, h_eq⟩ := h
  cases h_eq
  rw [Function.update_self]
  rcases RandomPermutation.mem_support_forgetfulAnswer hbc with ⟨hl, hc⟩ | ⟨_, hc⟩
  · dsimp only at hc
    simpa [hc, cachedAnswer] using hl
  · dsimp only at hc
    simp [hc]

end Runs

/-! ### Oracle evaluation of the iterated hash -/

section Programs

variable (v₀ : B) (s : PGVScheme)

/-- Evaluate the iterated hash of `M` from `h` with forward ideal-cipher queries. -/
private def mdEval : B → List B → OracleComp (Spec B B) B
  | h, [] => pure h
  | h, m :: M => do
    let y ← query (spec := Spec B B)
      (s.keyArg.eval v₀ h m, PermQuery.forward (s.inputArg.eval v₀ h m))
    mdEval (y + s.maskArg.eval v₀ h m) M

variable {v₀ s}

omit [DecidableEq B] in
private theorem isQueryBounded_mdEval (h : B) (M : List B) :
    IsQueryBounded (mdEval v₀ s h M) M.length := by
  induction M generalizing h with
  | nil => exact IsCostBounded.pure _ _
  | cons m M ih =>
    simpa [mdEval, add_comm] using IsCostBounded.bind (IsCostBounded.query _) fun y => ih _

omit [DecidableEq B] in
private theorem interpret_mdEval (E : B → Equiv.Perm B) (h : B) (M : List B) :
    interpret (fun (q : Query B B) => PMF.pure (evalPerm (E q.1) q.2)) (mdEval v₀ s h M) =
      PMF.pure (pgvMD v₀ s E h M) := by
  induction M generalizing h with
  | nil => simp [mdEval, interp_norm, pmf_norm]
  | cons m M ih => simp [mdEval, interp_norm, pmf_norm, ih, pgvCompress]

variable [Fintype B]

/-- With the flag down, the oracle evaluation of `M` from `h` is the walk of `M` in the final
cache. -/
private theorem walk_of_mdEval (hs : s.IsDecodable) {h₀ : B} {T : Finset B} (hT : h₀ ∈ T)
    (h : B) (M : List B) {st : (B → Cache B) × Bool} (hst : st.2 = false)
    (hinv : WalkInv v₀ s h₀ T st.1) :
    ∀ x ∈ ((interpret (flagAnswer v₀ s T) (mdEval v₀ s h M)).run st).support,
      x.2.2 = false → walk v₀ s x.2.1 h M = some x.1 := by
  induction M generalizing h st with
  | nil =>
    intro x hx _
    simp only [mdEval, interp_norm, pmf_norm, PMF.mem_support_pure_iff] at hx
    subst hx
    rfl
  | cons m M ih =>
    intro x hx hxf
    simp only [mdEval, interp_norm, pmf_norm, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have hyf : y.2.2 = false := flag_eq_false_of_mem_support_run_interpret_withLatch hx hxf
    obtain ⟨st, b⟩ := st
    simp only at hst
    subst hst
    obtain ⟨hinv₁, -⟩ := flag_step_good hs hT hinv hy hyf
    have hext := (run_good hs hT _ (st₀ := y.2.1) (fun _ => ⟨hinv₁, fun _ _ _ h => h⟩) x hx hxf).2
    dsimp only [StateT.run] at hy
    have hlk := lookup_of_mem_forward (mem_support_withLatch_iff.mp hy).1
    exact walk_cons.mpr ⟨y.1, hext _ _ _ hlk, ih _ hyf hinv₁ x hx hxf⟩

end Programs

/-! ### From the flagged sampler to the ideal cipher -/

section Reduction

variable {v₀ : B} {s : PGVScheme} [Fintype B]

/-- **Flag-to-cipher bound.** If a coin-fixed `n`-query check program can output `true` only when
the flag is raised, it outputs `true` against an ideal cipher with probability at most
`(C(n, 2) + n (|T| + 1 + 2n)) / |B|`. -/
private theorem uniform_le_of_flag (hkey : s.keyArg ≠ .h) (hs : s.IsDecodable) {T : Finset B}
    {P : OracleComp (Spec B B) Bool} {n : ℕ} (hP : IsQueryBounded P n)
    (hsupp : ∀ x ∈ ((interpret (flagAnswer v₀ s T) P).run ((fun _ => []), false)).support,
      x.1 = true → x.2.2 = true) :
    Pr[(PMF.pi fun _ : B => PMF.uniformOfFintype (Equiv.Perm B)).bind fun E =>
        interpret (fun (q : Query B B) => PMF.pure (evalPerm (E q.1) q.2)) P] ≤
      ((n.choose 2 : ℝ) + n * ((T.card + 1 : ℕ) + 2 * n)) * (Fintype.card B : ℝ)⁻¹ := by
  have h_diff := (abs_sub_le_iff.mp (by
    simpa only [PMF.bind_pure, Probability.PMF.monad_bind_eq_bind] using
      abs_sub_uniformPerm_forgetful_le hP (PMF.pure (α := Bool)) true)).1
  have hmap := OracleComp.run_interpret_withLatch_map_fst IdealCipher.forgetfulAnswer
    (fun st q a _ => freshHit v₀ s T st q a) P (fun _ => []) false
  have h_enn : (((interpret IdealCipher.forgetfulAnswer P).run fun _ => []).map Prod.fst) true ≤
      n * (((T.card + 1 : ℕ) : ℝ≥0∞) * (Fintype.card B : ℝ≥0∞)⁻¹ +
        n * (2 * (Fintype.card B : ℝ≥0∞)⁻¹)) := by
    rw [← hmap, PMF.map_comp]
    exact (Cslib.Probability.PMF.map_apply_le_toOuterMeasure _ Prod.fst true
      fun x hx hb => hsupp x hx hb).trans (flag_bad_le hkey hs hP)
  have h_forg : Pr[((interpret IdealCipher.forgetfulAnswer P).run fun _ => []).map Prod.fst] ≤
      n * ((T.card + 1 : ℕ) * (Fintype.card B : ℝ)⁻¹ + n * (2 * (Fintype.card B : ℝ)⁻¹)) := by
    ennreal_to_real using h_enn
  have key : (n.choose 2 : ℝ) * (Fintype.card B : ℝ)⁻¹ +
      n * ((T.card + 1 : ℕ) * (Fintype.card B : ℝ)⁻¹ + n * (2 * (Fintype.card B : ℝ)⁻¹)) =
      ((n.choose 2 : ℝ) + n * ((T.card + 1 : ℕ) + 2 * n)) * (Fintype.card B : ℝ)⁻¹ := by ring
  linarith

omit [AddCommGroup B] [DecidableEq B] [Fintype B] in
/-- A bound for every outcome of a finite sampler bounds the composed experiment. -/
private theorem bind_le_of_forall {α : Type} [Finite α] (μ : PMF α) {f : α → PMF Bool} {c : ℝ}
    (h : ∀ a, Pr[f a] ≤ c) : Pr[μ.bind f] ≤ c := by
  obtain ⟨a, -, ha⟩ := Cslib.Probability.PMF.exists_bind_apply_le μ f true
  exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _) ha).trans (h a)

end Reduction

/-! ### Collision resistance of the iterated hash -/

section Collision

variable {v₀ : B} {s : PGVScheme}

/-- After a collision finder outputs `M`: evaluate both messages through the oracle (when at most
`L` blocks long) and test for a collision. -/
private def mdCollisionCheck (v₀ : B) (s : PGVScheme) (h₀ : B) (L : ℕ) (M : List B × List B) :
    OracleComp (Spec B B) Bool :=
  if M.1.length ≤ L ∧ M.2.length ≤ L then do
    let z ← mdEval v₀ s h₀ M.1
    let z' ← mdEval v₀ s h₀ M.2
    return decide (M.1 ≠ M.2 ∧ z = z')
  else return false

private theorem isQueryBounded_mdCollisionCheck (h₀ : B) (L : ℕ)
    (M : List B × List B) : IsQueryBounded (mdCollisionCheck v₀ s h₀ L M) (L + L) := by
  unfold mdCollisionCheck
  split_ifs with hL
  · simpa using IsCostBounded.bind ((isQueryBounded_mdEval _ _).mono hL.1) fun _ =>
      IsCostBounded.bind ((isQueryBounded_mdEval _ _).mono hL.2) fun _ => IsCostBounded.pure _ 0
  · exact IsCostBounded.pure _ _

private theorem interpret_mdCollisionCheck (E : B → Equiv.Perm B) (h₀ : B) (L : ℕ)
    (M : List B × List B) :
    interpret (fun (q : Query B B) => PMF.pure (evalPerm (E q.1) q.2))
        (mdCollisionCheck v₀ s h₀ L M) =
      PMF.pure (decide (M.1 ≠ M.2 ∧ M.1.length ≤ L ∧ M.2.length ≤ L ∧
        pgvMD v₀ s E h₀ M.1 = pgvMD v₀ s E h₀ M.2)) := by
  unfold mdCollisionCheck
  split_ifs with hL
  · simp [interp_norm, pmf_norm, interpret_mdEval, hL]
  · simp only [interp_norm, pmf_norm]
    congr 1
    simp only [false_eq_decide_iff]
    tauto

private theorem walkInv_nil (h₀ : B) (T : Finset B) :
    WalkInv v₀ s h₀ T fun _ => [] := by
  have hnil : ∀ M z, walk v₀ s (fun _ => []) h₀ M = some z → M = [] ∧ z = h₀ := by
    intro M z hw
    cases M with
    | nil => exact ⟨rfl, (Option.some.inj hw).symm⟩
    | cons m M => simp [walk] at hw
  exact ⟨fun M M' z hM hM' => ((hnil _ _ hM).1).trans (hnil _ _ hM').1.symm,
    fun M z hM _ => (hnil _ _ hM).1⟩

variable [Fintype B]

/-- With the flag down, the collision check rejects. -/
private theorem mdCollisionCheck_false (hs : s.IsDecodable) (h₀ : B) (L : ℕ) (M : List B × List B)
    {st : (B → Cache B) × Bool} (hst : st.2 = false → WalkInv v₀ s h₀ {h₀} st.1) :
    ∀ x ∈ ((interpret (flagAnswer v₀ s {h₀}) (mdCollisionCheck v₀ s h₀ L M)).run st).support,
      x.2.2 = false → x.1 = false := by
  have hT : h₀ ∈ ({h₀} : Finset B) := Finset.mem_singleton_self _
  intro x hx hxf
  unfold mdCollisionCheck at hx
  split_ifs at hx with hL
  · supp_cases hx [interp_norm] with ⟨y, hy, y', hy', rfl⟩
    have hy'f : y'.2.2 = false := hxf
    have hyf : y.2.2 = false := flag_eq_false_of_mem_support_run_interpret_withLatch hy' hy'f
    have hstf : st.2 = false := flag_eq_false_of_mem_support_run_interpret_withLatch hy hyf
    have hinv₀ := hst hstf
    have hgood := run_good hs hT _ (st₀ := st.1) (fun _ => ⟨hinv₀, fun _ _ _ h => h⟩) y hy hyf
    have hgood' := run_good hs hT _ (st₀ := y.2.1) (fun _ => ⟨hgood.1, fun _ _ _ h => h⟩)
      y' hy' hy'f
    have hw₁ := walk_ext hgood'.2 (walk_of_mdEval hs hT h₀ M.1 hstf hinv₀ y hy hyf)
    have hw₂ := walk_of_mdEval hs hT h₀ M.2 hyf hgood.1 y' hy' hy'f
    simp only [decide_eq_false_iff_not, not_and]
    intro hne heq
    exact absurd (hgood'.1.1 _ _ _ hw₁ (heq ▸ hw₂)) hne
  · supp_cases hx [interp_norm]
    rfl

/-- The collision game as an average, over the finder's coins, of the ideal-cipher execution of
the coin-fixed finder followed by `mdCollisionCheck`. -/
private theorem pgvMDCollisionGame_eq (h₀ : B) (L : ℕ)
    (A : ProbOracleComp (Spec B B) (List B × List B)) :
    pgvMDCollisionGame v₀ s h₀ L A = (ProbOracleComp.coinLaw A).bind fun ω =>
      (PMF.pi fun _ : B => PMF.uniformOfFintype (Equiv.Perm B)).bind fun E =>
        interpret (fun (q : Query B B) => PMF.pure (evalPerm (E q.1) q.2))
          (ProbOracleComp.fixCoins A ω >>= mdCollisionCheck v₀ s h₀ L) := by
  unfold pgvMDCollisionGame icRun
  rw [IdealCipher.complete_nil]
  simp_rw [← fun E : B → Equiv.Perm B =>
    ProbOracleComp.bind_interpret_fixCoins A fun (q : Query B B) => evalPerm (E q.1) q.2,
    PMF.map_bind]
  pmf_swap with ω E
  rw [interpret_bind, Probability.PMF.monad_bind_eq_bind, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun M => (interpret_mdCollisionCheck E h₀ L M).symm)

/-- **Fixed-IV collision resistance of the iterated hash** ([BlackRogawayShrimpton2002], Section 4,
Theorem 4.1, p. 10, generalized to arbitrary finite additive commutative groups and every scheme
whose key is `m` or `w` and whose key and input arguments are distinct elements of `{h, m, w}`):
an adversary making at most `Q` ideal-cipher queries finds two distinct messages of at most `L`
blocks with equal `pgvMD` digests with probability at most
`(C(n, 2) + 2n(n + 1)) / |B|`, where `n = Q + 2L` counts its queries and the `2L` queries of
evaluating both messages. -/
theorem pgvMD_collision_le_of_keyArg (hkey : s.keyArg ≠ .h) (hs : s.IsDecodable) (h₀ : B)
    (L : ℕ) {A : ProbOracleComp (Spec B B) (List B × List B)} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Pr[pgvMDCollisionGame v₀ s h₀ L A] ≤
      (((Q + 2 * L).choose 2 : ℕ) + 2 * (Q + 2 * L : ℕ) * ((Q + 2 * L : ℕ) + 1) : ℝ) *
        (Fintype.card B : ℝ)⁻¹ := by
  rw [pgvMDCollisionGame_eq]
  refine bind_le_of_forall _ fun ω => ?_
  have hP : IsQueryBounded (ProbOracleComp.fixCoins A ω >>= mdCollisionCheck v₀ s h₀ L)
      (Q + 2 * L) := by
    simpa [two_mul] using IsCostBounded.bind (ProbOracleComp.isQueryBounded_fixCoins hQ ω)
      fun M => isQueryBounded_mdCollisionCheck (v₀ := v₀) (s := s) h₀ L M
  refine (uniform_le_of_flag (v₀ := v₀) hkey hs (T := {h₀}) hP ?_).trans (le_of_eq ?_)
  · intro x hx hx1
    simp only [interp_norm, pmf_norm, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have hgood := run_good hs (Finset.mem_singleton_self h₀) _ (st₀ := fun _ => [])
      (fun _ => ⟨walkInv_nil h₀ _, fun _ _ _ h => h⟩) y hy
    by_contra hxf
    have := mdCollisionCheck_false hs h₀ L y.1 (fun hyf => (hgood hyf).1) x hx
      (Bool.eq_false_iff.mpr hxf)
    simp [this] at hx1
  · simp only [Finset.card_singleton]
    push_cast
    ring

/-- **Group-2 fixed-IV collision resistance** ([BlackRogawayShrimpton2002], Section 4,
Theorem 4.1, p. 10): every group-2 scheme's iterated hash is
collision resistant from a fixed IV, with advantage `O((Q + 2L)² / |B|)` (counting the `2L`
evaluation queries explicitly on top of `Q`). -/
theorem pgvGroup2_fixedIV_collision_le (hs : s ∈ pgvGroup2) (h₀ : B) (L : ℕ)
    {A : ProbOracleComp (Spec B B) (List B × List B)} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Pr[pgvMDCollisionGame v₀ s h₀ L A] ≤
      (((Q + 2 * L).choose 2 : ℕ) + 2 * (Q + 2 * L : ℕ) * ((Q + 2 * L : ℕ) + 1) : ℝ) *
        (Fintype.card B : ℝ)⁻¹ :=
  pgvMD_collision_le_of_keyArg
    ((by decide : ∀ s ∈ pgvGroup2, s.keyArg ≠ .h) s hs) (isDecodable_of_mem_pgvGroup2 hs) h₀ L hQ

end Collision

/-! ### Inversion of the iterated hash -/

section Preimage

variable {v₀ : B} {s : PGVScheme}

/-- After an inverter outputs `M`: evaluate it through the oracle (when nonempty and at most `L`
blocks long) and compare with the target `σ`. -/
private def mdPreimageCheck (v₀ : B) (s : PGVScheme) (h₀ : B) (L : ℕ) (σ : B) (M : List B) :
    OracleComp (Spec B B) Bool :=
  if M ≠ [] ∧ M.length ≤ L then do
    let z ← mdEval v₀ s h₀ M
    return decide (z = σ)
  else return false

private theorem isQueryBounded_mdPreimageCheck (h₀ : B) (L : ℕ) (σ : B)
    (M : List B) : IsQueryBounded (mdPreimageCheck v₀ s h₀ L σ M) L := by
  unfold mdPreimageCheck
  split_ifs with hL
  · simpa using IsCostBounded.bind ((isQueryBounded_mdEval _ _).mono hL.2) fun z =>
      IsCostBounded.pure (decide (z = σ)) 0
  · exact IsCostBounded.pure _ _

private theorem interpret_mdPreimageCheck (E : B → Equiv.Perm B) (h₀ : B) (L : ℕ) (σ : B)
    (M : List B) :
    interpret (fun (q : Query B B) => PMF.pure (evalPerm (E q.1) q.2))
        (mdPreimageCheck v₀ s h₀ L σ M) =
      PMF.pure (decide (M ≠ [] ∧ M.length ≤ L ∧ pgvMD v₀ s E h₀ M = σ)) := by
  unfold mdPreimageCheck
  split_ifs with hL
  · simp [interp_norm, pmf_norm, interpret_mdEval, hL]
  · simp only [interp_norm, pmf_norm]
    congr 1
    simp only [false_eq_decide_iff]
    tauto

variable [Fintype B]

/-- With the flag down, the preimage check rejects. -/
private theorem mdPreimageCheck_false (hs : s.IsDecodable) (h₀ : B) (L : ℕ) (σ : B) (M : List B)
    {st : (B → Cache B) × Bool} (hst : st.2 = false → WalkInv v₀ s h₀ {h₀, σ} st.1) :
    ∀ x ∈ ((interpret (flagAnswer v₀ s {h₀, σ}) (mdPreimageCheck v₀ s h₀ L σ M)).run
      st).support, x.2.2 = false → x.1 = false := by
  have hT : h₀ ∈ ({h₀, σ} : Finset B) := by simp
  intro x hx hxf
  unfold mdPreimageCheck at hx
  split_ifs at hx with hL
  · supp_cases hx [interp_norm] with ⟨y, hy, rfl⟩
    have hyf : y.2.2 = false := hxf
    have hstf : st.2 = false := flag_eq_false_of_mem_support_run_interpret_withLatch hy hyf
    have hgood := run_good hs hT _ (st₀ := st.1) (fun _ => ⟨hst hstf, fun _ _ _ h => h⟩) y hy hyf
    have hw := walk_of_mdEval hs hT h₀ M hstf (hst hstf) y hy hyf
    simp only [decide_eq_false_iff_not]
    intro heq
    exact hL.1 (hgood.1.2 _ _ hw (by simp [heq]))
  · supp_cases hx [interp_norm]
    rfl

private theorem pgvMDPreimageGame_eq (h₀ : B) (L : ℕ) (σ : B)
    (A : ProbOracleComp (Spec B B) (List B)) :
    pgvMDPreimageGame v₀ s h₀ L σ A = (ProbOracleComp.coinLaw A).bind fun ω =>
      (PMF.pi fun _ : B => PMF.uniformOfFintype (Equiv.Perm B)).bind fun E =>
        interpret (fun (q : Query B B) => PMF.pure (evalPerm (E q.1) q.2))
          (ProbOracleComp.fixCoins A ω >>= mdPreimageCheck v₀ s h₀ L σ) := by
  unfold pgvMDPreimageGame icRun
  rw [IdealCipher.complete_nil]
  simp_rw [← fun E : B → Equiv.Perm B =>
    ProbOracleComp.bind_interpret_fixCoins A fun (q : Query B B) => evalPerm (E q.1) q.2,
    PMF.map_bind]
  pmf_swap with ω E
  rw [interpret_bind, Probability.PMF.monad_bind_eq_bind, ← PMF.bind_pure_comp]
  exact congrArg _ (funext fun M => (interpret_mdPreimageCheck E h₀ L σ M).symm)

/-- **Fixed-IV preimage resistance of the iterated hash** (birthday bound for nonempty messages
`M ≠ []`, for every scheme whose key is `m` or `w` and whose key and input arguments are distinct
elements of `{h, m, w}`): for every fixed target `σ`, an adversary making at most `Q` ideal-cipher
queries finds a nonempty message `M ≠ []` of at most `L` blocks hashing to `σ` with probability at
most `(C(n, 2) + n(2n + 3)) / |B|`, where `n = Q + L`. -/
theorem pgvMD_preimage_le_of_keyArg (hkey : s.keyArg ≠ .h) (hs : s.IsDecodable) (h₀ : B)
    (L : ℕ) (σ : B) {A : ProbOracleComp (Spec B B) (List B)} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Pr[pgvMDPreimageGame v₀ s h₀ L σ A] ≤
      (((Q + L).choose 2 : ℕ) + (Q + L : ℕ) * (2 * (Q + L : ℕ) + 3) : ℝ) *
        (Fintype.card B : ℝ)⁻¹ := by
  rw [pgvMDPreimageGame_eq]
  refine bind_le_of_forall _ fun ω => ?_
  have hP : IsQueryBounded (ProbOracleComp.fixCoins A ω >>= mdPreimageCheck v₀ s h₀ L σ)
      (Q + L) :=
    IsCostBounded.bind (ProbOracleComp.isQueryBounded_fixCoins hQ ω)
      fun M => isQueryBounded_mdPreimageCheck (v₀ := v₀) (s := s) h₀ L σ M
  refine (uniform_le_of_flag (v₀ := v₀) hkey hs (T := {h₀, σ}) hP ?_).trans ?_
  · intro x hx hx1
    simp only [interp_norm, pmf_norm, PMF.mem_support_bind_iff] at hx
    obtain ⟨y, hy, hx⟩ := hx
    have hgood := run_good hs (by simp) _ (st₀ := fun _ => [])
      (fun _ => ⟨walkInv_nil h₀ _, fun _ _ _ h => h⟩) y hy
    by_contra hxf
    have := mdPreimageCheck_false hs h₀ L σ y.1 (fun hyf => (hgood hyf).1) x hx
      (Bool.eq_false_iff.mpr hxf)
    simp [this] at hx1
  · have hT : (({h₀, σ} : Finset B).card + 1 : ℕ) ≤ 3 := by
      have := Finset.card_insert_le h₀ ({σ} : Finset B)
      simp only [Finset.card_singleton] at this
      omega
    have hT' : ((({h₀, σ} : Finset B).card + 1 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hT
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    have hn : (0 : ℝ) ≤ (Q + L : ℕ) := Nat.cast_nonneg _
    nlinarith

/-- **Group-2 fixed-IV preimage resistance** (birthday bound for nonempty messages `M ≠ []`) at
every fixed target `σ`. -/
theorem pgvGroup2_fixedIV_preimage_le (hs : s ∈ pgvGroup2) (h₀ : B) (L : ℕ) (σ : B)
    {A : ProbOracleComp (Spec B B) (List B)} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    Pr[pgvMDPreimageGame v₀ s h₀ L σ A] ≤
      (((Q + L).choose 2 : ℕ) + (Q + L : ℕ) * (2 * (Q + L : ℕ) + 3) : ℝ) *
        (Fintype.card B : ℝ)⁻¹ :=
  pgvMD_preimage_le_of_keyArg ((by decide : ∀ s ∈ pgvGroup2, s.keyArg ≠ .h) s hs)
    (isDecodable_of_mem_pgvGroup2 hs) h₀ L σ hQ

/-- **Group-2 fixed-IV inversion resistance** ([BlackRogawayShrimpton2002], Section 6,
Theorem 6.4, p. 12, `Adv^inv_H`, uniformly random target): for nonempty output messages `M ≠ []`
of at most `L` blocks, every adversary making at most `Q` queries succeeds with probability at most
`(C(Q + L, 2) + (Q + L)(2(Q + L) + 3)) / |B|` (unlike BRS Definition 2.3, `pgvMDInversionGame`
excludes the empty string `ε`, and counts the `L` evaluation queries explicitly via `Q + L`). -/
theorem pgvGroup2_fixedIV_inversion_le (hs : s ∈ pgvGroup2) (h₀ : B) (L : ℕ)
    {A : B → ProbOracleComp (Spec B B) (List B)} {Q : ℕ} (hQ : ∀ σ, (A σ).IsQueryBounded Q) :
    Pr[pgvMDInversionGame v₀ s h₀ L A] ≤
      (((Q + L).choose 2 : ℕ) + (Q + L : ℕ) * (2 * (Q + L : ℕ) + 3) : ℝ) *
        (Fintype.card B : ℝ)⁻¹ :=
  bind_le_of_forall _ fun σ => pgvGroup2_fixedIV_preimage_le hs h₀ L σ (hQ σ)

end Preimage

end Cslib.IdealCipher
