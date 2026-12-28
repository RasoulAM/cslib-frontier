/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.IdealCipher.PGV64.Basic

import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.PRHL

/-!
# Explicit attacks on the broken PGV schemes

[BlackRogawayShrimpton2002] (Section 1, Section 4, and Appendix A / Figure 6) and
[PreneelGovaertsVandewalle1993] show that 44 of the 64 PGV compression functions
`f(h, m) = E_a(b) + c` (`pgvCompress`) yield an iterated hash `pgvMD` that is trivially broken in
the ideal-cipher model, and that the 8 group-2 schemes are broken as compression functions
(free-start collisions), even though their iteration from a fixed initial value is secure.

Over a finite additive group `B` of exponent `2` (such as bit strings under exclusive or), we
split the 44 broken schemes into seven families, each with a structural identity of the
compression function and an explicit adversary making at most `2` ideal-cipher queries that
outputs a collision of the iterated hash, of messages of at most `2` blocks, with probability `1`:

1. `pgvBrokenMIndep` (`a, b, c ∈ {h, v}`): `f(h, m) = f(h, 0)`.
2. `pgvBrokenFwdSolve` (`a, b ∈ {h, v}`, `c ∈ {m, w}`): `f(h, m) = f(h, 0) + m`.
3. `pgvBrokenInvSolve` (`a, c ∈ {h, v}`, `b ∈ {m, w}`): `m` is solved by one inverse query.
4. `pgvBrokenHIndep` (`a, b, c ∈ {m, v}`): `f(h, m) = f(0, m)`.
5. `pgvBrokenWOnly` (`a, b, c ∈ {w, v}`): `f(h, m) = f(0, h + m)`.
6. `pgvBrokenSwap` (`a, b ∈ {m, v}`, `c ∈ {h, w}`): `f(h, m) = f(0, m) + h`.
7. `pgvBrokenSwapW` (`a, b ∈ {w, v}`, `c ∈ {h, m}`): `f(h, m) = f(0, h + m) + h`.

## Main definitions

* `pgvBrokenMIndep`, …, `pgvBrokenSwapW`: the seven attack families.
* `pgvMIndepAdversary`, …, `pgvSwapWAdversary`: the explicit iterated-hash collision finders.
* `pgvGroup2FreeStartAdversary`: a two-query free-start collision finder for group 2.

## Main results

* `mem_pgvBroken_iff`: the seven families (of sizes `8, 8, 8, 5, 5, 5, 5`) partition
  `pgvBroken`.
* `pgvBroken_all44_attacked`: every one of the 44 remaining schemes has a `2`-query adversary
  winning `pgvMDCollisionGame` with probability `1` ([BlackRogawayShrimpton2002], Section 1,
  pp. 2–4; Figure 6 and Appendix A, p. 14).
* `pgvGroup2_freeStart_broken`: every group-2 compression function has a `2`-query free-start
  collision finder winning `collisionGame` with probability `1` ([BlackRogawayShrimpton2002],
  Section 4, p. 9).

## References

* [B. Preneel, R. Govaerts, and J. Vandewalle, *Hash Functions Based on Block Ciphers: A
  Synthetic Approach*][PreneelGovaertsVandewalle1993], CRYPTO '93, pp. 368–378.
* [J. Black, P. Rogaway, and T. Shrimpton, *Black-Box Analysis of the Block-Cipher-Based
  Hash-Function Constructions from PGV*][BlackRogawayShrimpton2002], CRYPTO 2002, pp. 320–335
  (full version, May 31, 2002, Figures 1–2, pp. 3–4; Section 4, p. 9; Figure 6 and
  Appendix A, p. 14).
-/

public section

namespace Cslib.IdealCipher

open Cslib Cslib.OracleComp Cslib.RandomPermutation

/-! ### The seven attack families -/

/-- Family 1: `a, b, c ∈ {h, v}`, so `f(h, m)` does not depend on `m`. -/
@[expose]
def pgvBrokenMIndep : Finset PGVScheme :=
  Finset.univ.filter fun s =>
    s.keyArg ∈ [.h, .v] ∧ s.inputArg ∈ [.h, .v] ∧ s.maskArg ∈ [.h, .v]

/-- Family 2: `a, b ∈ {h, v}` and `c ∈ {m, w}`, so `f(h, m) = f(h, 0) + m`. -/
@[expose]
def pgvBrokenFwdSolve : Finset PGVScheme :=
  Finset.univ.filter fun s =>
    s.keyArg ∈ [.h, .v] ∧ s.inputArg ∈ [.h, .v] ∧ s.maskArg ∈ [.m, .w]

/-- Family 3: `a, c ∈ {h, v}` and `b ∈ {m, w}`, so `m ↦ f(h, m)` is a cipher inverse away. -/
@[expose]
def pgvBrokenInvSolve : Finset PGVScheme :=
  Finset.univ.filter fun s =>
    s.keyArg ∈ [.h, .v] ∧ s.inputArg ∈ [.m, .w] ∧ s.maskArg ∈ [.h, .v]

/-- Family 4: `a, b, c ∈ {m, v}` (outside families 1–3), so `f(h, m) = f(0, m)`. -/
@[expose]
def pgvBrokenHIndep : Finset PGVScheme :=
  Finset.univ.filter fun s =>
    s.keyArg ∈ [.m, .v] ∧ s.inputArg ∈ [.m, .v] ∧ s.maskArg ∈ [.m, .v] ∧
      (s.keyArg = .m ∨ s.inputArg ≠ .v ∧ s.maskArg ≠ .v)

/-- Family 5: `a, b, c ∈ {w, v}` (outside families 1–3), so `f(h, m) = f(0, h + m)`. -/
@[expose]
def pgvBrokenWOnly : Finset PGVScheme :=
  Finset.univ.filter fun s =>
    s.keyArg ∈ [.w, .v] ∧ s.inputArg ∈ [.w, .v] ∧ s.maskArg ∈ [.w, .v] ∧
      (s.keyArg = .w ∨ s.inputArg ≠ .v ∧ s.maskArg ≠ .v)

/-- Family 6: `a, b ∈ {m, v}` and `c ∈ {h, w}` (outside families 1–3), so
`f(h, m) = f(0, m) + h`. -/
@[expose]
def pgvBrokenSwap : Finset PGVScheme :=
  Finset.univ.filter fun s =>
    s.keyArg ∈ [.m, .v] ∧ s.inputArg ∈ [.m, .v] ∧ s.maskArg ∈ [.h, .w] ∧
      (s.keyArg = .m ∨ s.inputArg ≠ .v ∧ s.maskArg ≠ .h)

/-- Family 7: `a, b ∈ {w, v}` and `c ∈ {h, m}` (outside families 1–3), so
`f(h, m) = f(0, h + m) + h` in exponent `2`. -/
@[expose]
def pgvBrokenSwapW : Finset PGVScheme :=
  Finset.univ.filter fun s =>
    s.keyArg ∈ [.w, .v] ∧ s.inputArg ∈ [.w, .v] ∧ s.maskArg ∈ [.h, .m] ∧
      (s.keyArg = .w ∨ s.inputArg ≠ .v ∧ s.maskArg ≠ .h)

/-- The seven attack families have sizes `8, 8, 8, 5, 5, 5, 5`. -/
theorem card_pgvBroken_families :
    pgvBrokenMIndep.card = 8 ∧ pgvBrokenFwdSolve.card = 8 ∧ pgvBrokenInvSolve.card = 8 ∧
      pgvBrokenHIndep.card = 5 ∧ pgvBrokenWOnly.card = 5 ∧ pgvBrokenSwap.card = 5 ∧
      pgvBrokenSwapW.card = 5 := by
  decide

/-- The seven attack families cover exactly the 44 broken schemes. -/
theorem mem_pgvBroken_iff :
    ∀ s, s ∈ pgvBroken ↔ s ∈ pgvBrokenMIndep ∨ s ∈ pgvBrokenFwdSolve ∨ s ∈ pgvBrokenInvSolve ∨
      s ∈ pgvBrokenHIndep ∨ s ∈ pgvBrokenWOnly ∨ s ∈ pgvBrokenSwap ∨ s ∈ pgvBrokenSwapW := by
  rintro ⟨a, b, c⟩
  simp only [pgvBroken, pgvGroup1, pgvGroup2, pgvBrokenMIndep, pgvBrokenFwdSolve,
    pgvBrokenInvSolve, pgvBrokenHIndep, pgvBrokenWOnly, pgvBrokenSwap, pgvBrokenSwapW,
    Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    List.mem_cons, List.not_mem_nil, or_false]
  cases a <;> cases b <;> cases c <;> simp

/-! ### Argument-level identities -/

variable {B : Type}

section Args

variable [AddCommGroup B] {a : PGVArg} (v₀ h m : B)

private theorem eval_of_mem_hv (ha : a ∈ [PGVArg.h, .v]) : a.eval v₀ h m = a.eval v₀ h 0 := by
  cases a <;> simp_all

private theorem eval_of_mem_mw (ha : a ∈ [PGVArg.m, .w]) :
    a.eval v₀ h m = a.eval v₀ h 0 + m := by
  cases a <;> simp_all

private theorem eval_of_mem_mv (ha : a ∈ [PGVArg.m, .v]) : a.eval v₀ h m = a.eval v₀ 0 m := by
  cases a <;> simp_all

private theorem eval_of_mem_hw (ha : a ∈ [PGVArg.h, .w]) :
    a.eval v₀ h m = a.eval v₀ 0 m + h := by
  cases a <;> simp_all [add_comm]

private theorem eval_of_mem_wv (ha : a ∈ [PGVArg.w, .v]) :
    a.eval v₀ h m = a.eval v₀ 0 (h + m) := by
  cases a <;> simp_all

private theorem eval_of_mem_hm (hB : ∀ x : B, x + x = 0) (ha : a ∈ [PGVArg.h, .m]) :
    a.eval v₀ h m = a.eval v₀ 0 (h + m) + h := by
  cases a <;> simp_all [add_comm h m, add_assoc]

end Args

/-! ### Structural identities of the families -/

section Structure

variable [AddCommGroup B] (v₀ : B) {s : PGVScheme} (E : B → Equiv.Perm B) (h m : B)

/-- Family 1 compression functions ignore the message block. -/
theorem pgvCompress_of_mem_mIndep (hs : s ∈ pgvBrokenMIndep) :
    pgvCompress v₀ s E (h, m) = pgvCompress v₀ s E (h, 0) := by
  obtain ⟨ha, hb, hc⟩ := (Finset.mem_filter.1 hs).2
  simp only [pgvCompress]
  rw [eval_of_mem_hv v₀ h m ha, eval_of_mem_hv v₀ h m hb, eval_of_mem_hv v₀ h m hc]

/-- Family 2 compression functions satisfy `f(h, m) = f(h, 0) + m`. -/
theorem pgvCompress_of_mem_fwdSolve (hs : s ∈ pgvBrokenFwdSolve) :
    pgvCompress v₀ s E (h, m) = pgvCompress v₀ s E (h, 0) + m := by
  obtain ⟨ha, hb, hc⟩ := (Finset.mem_filter.1 hs).2
  simp only [pgvCompress]
  rw [eval_of_mem_hv v₀ h m ha, eval_of_mem_hv v₀ h m hb, eval_of_mem_mw v₀ h m hc, add_assoc]

/-- Family 3 compression functions satisfy `f(h, m) = E_{a(h, 0)}(b(h, 0) + m) + c(h, 0)`. -/
theorem pgvCompress_of_mem_invSolve (hs : s ∈ pgvBrokenInvSolve) :
    pgvCompress v₀ s E (h, m) = E (s.keyArg.eval v₀ h 0) (s.inputArg.eval v₀ h 0 + m) +
      s.maskArg.eval v₀ h 0 := by
  obtain ⟨ha, hb, hc⟩ := (Finset.mem_filter.1 hs).2
  simp only [pgvCompress]
  rw [eval_of_mem_hv v₀ h m ha, eval_of_mem_mw v₀ h m hb, eval_of_mem_hv v₀ h m hc]

/-- Family 4 compression functions ignore the chaining value. -/
theorem pgvCompress_of_mem_hIndep (hs : s ∈ pgvBrokenHIndep) :
    pgvCompress v₀ s E (h, m) = pgvCompress v₀ s E (0, m) := by
  obtain ⟨ha, hb, hc, -⟩ := (Finset.mem_filter.1 hs).2
  simp only [pgvCompress]
  rw [eval_of_mem_mv v₀ h m ha, eval_of_mem_mv v₀ h m hb, eval_of_mem_mv v₀ h m hc]

/-- Family 5 compression functions depend only on `w = h + m`. -/
theorem pgvCompress_of_mem_wOnly (hs : s ∈ pgvBrokenWOnly) :
    pgvCompress v₀ s E (h, m) = pgvCompress v₀ s E (0, h + m) := by
  obtain ⟨ha, hb, hc, -⟩ := (Finset.mem_filter.1 hs).2
  simp only [pgvCompress]
  rw [eval_of_mem_wv v₀ h m ha, eval_of_mem_wv v₀ h m hb, eval_of_mem_wv v₀ h m hc]

/-- Family 6 compression functions satisfy `f(h, m) = f(0, m) + h`. -/
theorem pgvCompress_of_mem_swap (hs : s ∈ pgvBrokenSwap) :
    pgvCompress v₀ s E (h, m) = pgvCompress v₀ s E (0, m) + h := by
  obtain ⟨ha, hb, hc, -⟩ := (Finset.mem_filter.1 hs).2
  simp only [pgvCompress]
  rw [eval_of_mem_mv v₀ h m ha, eval_of_mem_mv v₀ h m hb, eval_of_mem_hw v₀ h m hc, add_assoc]

/-- Family 7 compression functions satisfy `f(h, m) = f(0, h + m) + h` in exponent `2`. -/
theorem pgvCompress_of_mem_swapW (hB : ∀ x : B, x + x = 0) (hs : s ∈ pgvBrokenSwapW) :
    pgvCompress v₀ s E (h, m) = pgvCompress v₀ s E (0, h + m) + h := by
  obtain ⟨ha, hb, hc, -⟩ := (Finset.mem_filter.1 hs).2
  simp only [pgvCompress]
  rw [eval_of_mem_wv v₀ h m ha, eval_of_mem_wv v₀ h m hb, eval_of_mem_hm v₀ h m hB hc,
    add_assoc]

end Structure

/-! ### The adversaries -/

/-- Family 1 attack (no queries): the one-block messages `u` and `u'`. -/
@[expose]
def pgvMIndepAdversary (u u' : B) : ProbOracleComp (Spec B B) (List B × List B) :=
  pure ([u], [u'])

/-- Family 2 attack: with `h₁ = f(h₀, u)` and `z = f(h₁, 0)`, the block `z + h₁` is a fixed
point `f(h₁, z + h₁) = h₁`, so `u` collides with `u (z + h₁)`. -/
@[expose]
def pgvFwdSolveAdversary [Add B] [Zero B] (v₀ : B) (s : PGVScheme) (h₀ u : B) :
    ProbOracleComp (Spec B B) (List B × List B) := do
  let h₁ ← pgvQuery v₀ s (h₀, u)
  let z ← pgvQuery v₀ s (h₁, 0)
  return ([u], [u, z + h₁])

/-- Family 3 attack: with `h₁ = f(h₀, u)`, one inverse query solves `f(h₁, m) = h₁` for `m`, so
`u` collides with `u m`. -/
@[expose]
def pgvInvSolveAdversary [AddCommGroup B] (v₀ : B) (s : PGVScheme) (h₀ u : B) :
    ProbOracleComp (Spec B B) (List B × List B) := do
  let h₁ ← pgvQuery v₀ s (h₀, u)
  let x ← ProbOracleComp.query (spec := Spec B B)
    (s.keyArg.eval v₀ h₁ 0, PermQuery.inverse (h₁ - s.maskArg.eval v₀ h₁ 0))
  return ([u], [u, x - s.inputArg.eval v₀ h₁ 0])

/-- Family 4 attack (no queries): `u` collides with `u' u`. -/
@[expose]
def pgvHIndepAdversary (u u' : B) : ProbOracleComp (Spec B B) (List B × List B) :=
  pure ([u], [u', u])

/-- Family 5 attack: with `h₁ = f(h₀, u')`, the message `u' (h₁ + h₀ + u)` collides with `u`. -/
@[expose]
def pgvWOnlyAdversary [Add B] (v₀ : B) (s : PGVScheme) (h₀ u u' : B) :
    ProbOracleComp (Spec B B) (List B × List B) := do
  let h₁ ← pgvQuery v₀ s (h₀, u')
  return ([u], [u', h₁ + h₀ + u])

/-- Family 6 attack (no queries): `u u'` collides with `u' u`. -/
@[expose]
def pgvSwapAdversary (u u' : B) : ProbOracleComp (Spec B B) (List B × List B) :=
  pure ([u, u'], [u', u])

/-- Family 7 attack: with `G x = f(0, x)`, the messages `(u + h₀) (u' + h₁)` and
`(u' + h₀) (u + h₁')` both hash to `G u + G u' + h₀`, where `h₁ = f(h₀, u + h₀)` and
`h₁' = f(h₀, u' + h₀)`. -/
@[expose]
def pgvSwapWAdversary [Add B] (v₀ : B) (s : PGVScheme) (h₀ u u' : B) :
    ProbOracleComp (Spec B B) (List B × List B) := do
  let h₁ ← pgvQuery v₀ s (h₀, u + h₀)
  let h₁' ← pgvQuery v₀ s (h₀, u' + h₀)
  return ([u + h₀, u' + h₁], [u' + h₀, u + h₁'])

/-! ### Query bounds -/

/-- `pgvFwdSolveAdversary` makes at most `2` ideal-cipher queries. -/
theorem isQueryBounded_pgvFwdSolveAdversary [Add B] [Zero B] (v₀ : B) (s : PGVScheme)
    (h₀ u : B) : (pgvFwdSolveAdversary v₀ s h₀ u).IsQueryBounded 2 :=
  IsCostBounded.bind (isQueryBounded_pgvQuery _ _ _) fun _ =>
    IsCostBounded.bind (isQueryBounded_pgvQuery _ _ _) fun _ => IsCostBounded.pure _ 0

/-- `pgvInvSolveAdversary` makes at most `2` ideal-cipher queries. -/
theorem isQueryBounded_pgvInvSolveAdversary [AddCommGroup B] (v₀ : B) (s : PGVScheme)
    (h₀ u : B) : (pgvInvSolveAdversary v₀ s h₀ u).IsQueryBounded 2 :=
  IsCostBounded.bind (isQueryBounded_pgvQuery _ _ _) fun _ =>
    IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ => IsCostBounded.pure _ 0

/-- `pgvWOnlyAdversary` makes at most `2` ideal-cipher queries. -/
theorem isQueryBounded_pgvWOnlyAdversary [Add B] (v₀ : B) (s : PGVScheme) (h₀ u u' : B) :
    (pgvWOnlyAdversary v₀ s h₀ u u').IsQueryBounded 2 :=
  (IsCostBounded.bind (isQueryBounded_pgvQuery _ _ _) fun _ => IsCostBounded.pure _ 0).mono
    (by omega)

/-- `pgvSwapWAdversary` makes at most `2` ideal-cipher queries. -/
theorem isQueryBounded_pgvSwapWAdversary [Add B] (v₀ : B) (s : PGVScheme) (h₀ u u' : B) :
    (pgvSwapWAdversary v₀ s h₀ u u').IsQueryBounded 2 :=
  IsCostBounded.bind (isQueryBounded_pgvQuery _ _ _) fun _ =>
    IsCostBounded.bind (isQueryBounded_pgvQuery _ _ _) fun _ => IsCostBounded.pure _ 0

/-! ### The attacks win with probability one -/

section Wins

variable [AddCommGroup B] [Fintype B] [DecidableEq B] {u u' : B} {v₀ h₀ : B} {s : PGVScheme}
  {L : ℕ}

/-- Family 1: `pgvMIndepAdversary` finds an iterated-hash collision with probability `1`. -/
theorem pgvMIndepAdversary_wins (hu : u ≠ u') (hs : s ∈ pgvBrokenMIndep) (hL : 2 ≤ L) :
    pgvMDCollisionGame v₀ s h₀ L (pgvMIndepAdversary u u') = PMF.pure true :=
  pgvMDCollisionGame_eq_pure_true (fun _ => ([u], [u'])) (fun _ => rfl) fun E => by
    refine ⟨by simpa using hu, by simpa using Nat.le_of_succ_le hL,
      by simpa using Nat.le_of_succ_le hL, ?_⟩
    simp only [pgvMD_cons, pgvMD_nil]
    rw [pgvCompress_of_mem_mIndep v₀ E h₀ u hs, pgvCompress_of_mem_mIndep v₀ E h₀ u' hs]

/-- Family 2: `pgvFwdSolveAdversary` finds an iterated-hash collision with probability `1`. -/
theorem pgvFwdSolveAdversary_wins (hB : ∀ x : B, x + x = 0) (hs : s ∈ pgvBrokenFwdSolve)
    (hL : 2 ≤ L) (u : B) :
    pgvMDCollisionGame v₀ s h₀ L (pgvFwdSolveAdversary v₀ s h₀ u) = PMF.pure true := by
  refine pgvMDCollisionGame_eq_pure_true (fun E => ([u], [u,
    pgvCompress v₀ s E (pgvCompress v₀ s E (h₀, u), 0) + pgvCompress v₀ s E (h₀, u)]))
    (fun E => by simp only [pgvFwdSolveAdversary, icRun, pgvQuery, pgvCompress, interp_norm,
      rhl_inline, evalPerm_forward]) fun E => ⟨by nofun, Nat.le_of_succ_le hL, hL, ?_⟩
  simp only [pgvMD_cons, pgvMD_nil]
  rw [pgvCompress_of_mem_fwdSolve v₀ E _ (_ + _) hs, ← add_assoc, hB, zero_add]

/-- Family 3: `pgvInvSolveAdversary` finds an iterated-hash collision with probability `1`. -/
theorem pgvInvSolveAdversary_wins (hs : s ∈ pgvBrokenInvSolve) (hL : 2 ≤ L) (u : B) :
    pgvMDCollisionGame v₀ s h₀ L (pgvInvSolveAdversary v₀ s h₀ u) = PMF.pure true := by
  refine pgvMDCollisionGame_eq_pure_true (fun E => ([u], [u,
    (fun h₁ => (E (s.keyArg.eval v₀ h₁ 0)).symm (h₁ - s.maskArg.eval v₀ h₁ 0) -
      s.inputArg.eval v₀ h₁ 0) (pgvCompress v₀ s E (h₀, u))]))
    (fun E => by simp only [pgvInvSolveAdversary, icRun, pgvQuery, pgvCompress, interp_norm,
      rhl_inline, evalPerm_forward, evalPerm_inverse])
    fun E => ⟨by nofun, Nat.le_of_succ_le hL, hL, ?_⟩
  simp only [pgvMD_cons, pgvMD_nil, pgvCompress_of_mem_invSolve v₀ E _ _ hs, add_sub_cancel,
    Equiv.apply_symm_apply, sub_add_cancel]

/-- Family 4: `pgvHIndepAdversary` finds an iterated-hash collision with probability `1`. -/
theorem pgvHIndepAdversary_wins (hs : s ∈ pgvBrokenHIndep) (hL : 2 ≤ L) (u u' : B) :
    pgvMDCollisionGame v₀ s h₀ L (pgvHIndepAdversary u u') = PMF.pure true :=
  pgvMDCollisionGame_eq_pure_true (fun _ => ([u], [u', u])) (fun _ => rfl) fun E => by
    refine ⟨by simp, by simpa using Nat.le_of_succ_le hL, by simpa using hL, ?_⟩
    simp only [pgvMD_cons, pgvMD_nil]
    rw [pgvCompress_of_mem_hIndep v₀ E (pgvCompress v₀ s E (h₀, u')) u hs,
      pgvCompress_of_mem_hIndep v₀ E h₀ u hs]

/-- Family 5: `pgvWOnlyAdversary` finds an iterated-hash collision with probability `1`. -/
theorem pgvWOnlyAdversary_wins (hB : ∀ x : B, x + x = 0) (hs : s ∈ pgvBrokenWOnly)
    (hL : 2 ≤ L) (u u' : B) :
    pgvMDCollisionGame v₀ s h₀ L (pgvWOnlyAdversary v₀ s h₀ u u') = PMF.pure true := by
  refine pgvMDCollisionGame_eq_pure_true (fun E => ([u], [u',
    pgvCompress v₀ s E (h₀, u') + h₀ + u]))
    (fun E => by simp only [pgvWOnlyAdversary, icRun, pgvQuery, pgvCompress, interp_norm,
      rhl_inline, evalPerm_forward]) fun E => ⟨by nofun, Nat.le_of_succ_le hL, hL, ?_⟩
  simp only [pgvMD_cons, pgvMD_nil, pgvCompress_of_mem_wOnly v₀ E _ _ hs, ← add_assoc, hB,
    zero_add]

/-- Family 6: `pgvSwapAdversary` finds an iterated-hash collision with probability `1`. -/
theorem pgvSwapAdversary_wins (hu : u ≠ u') (hs : s ∈ pgvBrokenSwap) (hL : 2 ≤ L) :
    pgvMDCollisionGame v₀ s h₀ L (pgvSwapAdversary u u') = PMF.pure true :=
  pgvMDCollisionGame_eq_pure_true (fun _ => ([u, u'], [u', u])) (fun _ => rfl) fun E => by
    refine ⟨by simp [hu], by simpa using hL, by simpa using hL, ?_⟩
    simp only [pgvMD_cons, pgvMD_nil]
    rw [pgvCompress_of_mem_swap v₀ E (pgvCompress v₀ s E (h₀, u)) u' hs,
      pgvCompress_of_mem_swap v₀ E (pgvCompress v₀ s E (h₀, u')) u hs,
      pgvCompress_of_mem_swap v₀ E h₀ u hs, pgvCompress_of_mem_swap v₀ E h₀ u' hs]
    abel

omit [Fintype B] [DecidableEq B] in
/-- In family 7, `f(h, x + h) = f(0, x) + h`. -/
private theorem pgvCompress_add_self_of_mem_swapW (hB : ∀ x : B, x + x = 0)
    (hs : s ∈ pgvBrokenSwapW) (E : B → Equiv.Perm B) (h x : B) :
    pgvCompress v₀ s E (h, x + h) = pgvCompress v₀ s E (0, x) + h := by
  rw [pgvCompress_of_mem_swapW v₀ E h _ hB hs, add_comm x h, ← add_assoc, hB, zero_add]

/-- Family 7: `pgvSwapWAdversary` finds an iterated-hash collision with probability `1`. -/
theorem pgvSwapWAdversary_wins (hB : ∀ x : B, x + x = 0) (hu : u ≠ u')
    (hs : s ∈ pgvBrokenSwapW) (hL : 2 ≤ L) :
    pgvMDCollisionGame v₀ s h₀ L (pgvSwapWAdversary v₀ s h₀ u u') = PMF.pure true := by
  refine pgvMDCollisionGame_eq_pure_true (fun E => ([u + h₀, u' + pgvCompress v₀ s E (h₀, u + h₀)],
    [u' + h₀, u + pgvCompress v₀ s E (h₀, u' + h₀)]))
    (fun E => by simp only [pgvSwapWAdversary, icRun, pgvQuery, pgvCompress, interp_norm,
      rhl_inline, evalPerm_forward])
    fun E => ⟨fun h => hu (add_right_cancel (List.cons.inj h).1), hL, hL, ?_⟩
  simp only [pgvMD_cons, pgvMD_nil, pgvCompress_add_self_of_mem_swapW hB hs, add_left_comm]

end Wins

/-! ### All 44 broken schemes -/

/-- **Two-query attacks on all 44 broken PGV schemes** ([BlackRogawayShrimpton2002], Section 1,
pp. 2–4; Figure 6 and Appendix A, p. 14): over a nontrivial finite group of exponent `2`
(`[Nontrivial B]`), each of the 44 broken PGV schemes has an explicit adversary making at most `2`
cipher queries that finds a collision of the fixed-IV iterated hash, with messages of at most `2`
blocks, with probability `1`. -/
theorem pgvBroken_all44_attacked [AddCommGroup B] [Fintype B] [DecidableEq B] [Nontrivial B]
    (hB : ∀ x : B, x + x = 0) (v₀ h₀ : B) {s : PGVScheme} (hs : s ∈ pgvBroken) :
    ∃ A : ProbOracleComp (Spec B B) (List B × List B),
      A.IsQueryBounded 2 ∧ ∀ L, 2 ≤ L → pgvMDCollisionGame v₀ s h₀ L A = PMF.pure true := by
  obtain ⟨u, u', hu⟩ := exists_pair_ne B
  rcases (mem_pgvBroken_iff s).1 hs with h | h | h | h | h | h | h
  · exact ⟨_, IsCostBounded.pure _ 2, fun L hL => pgvMIndepAdversary_wins hu h hL⟩
  · exact ⟨_, isQueryBounded_pgvFwdSolveAdversary v₀ s h₀ u,
      fun L hL => pgvFwdSolveAdversary_wins hB h hL u⟩
  · exact ⟨_, isQueryBounded_pgvInvSolveAdversary v₀ s h₀ u,
      fun L hL => pgvInvSolveAdversary_wins h hL u⟩
  · exact ⟨_, IsCostBounded.pure _ 2, fun L hL => pgvHIndepAdversary_wins h hL u u'⟩
  · exact ⟨_, isQueryBounded_pgvWOnlyAdversary v₀ s h₀ u u',
      fun L hL => pgvWOnlyAdversary_wins hB h hL u u'⟩
  · exact ⟨_, IsCostBounded.pure _ 2, fun L hL => pgvSwapAdversary_wins hu h hL⟩
  · exact ⟨_, isQueryBounded_pgvSwapWAdversary v₀ s h₀ u u',
      fun L hL => pgvSwapWAdversary_wins hB hu h hL⟩

/-! ### Free-start collisions for group 2 -/

/-- The value `κ(k)` of the mask of a group-2 scheme with key value `k`: the constant `v₀` if the
mask is `v`, and `k` itself otherwise (the mask equals the key). -/
private def pgvGroup2Mask (v₀ : B) (s : PGVScheme) (k : B) : B :=
  if s.maskArg = .v then v₀ else k

/-- A free-start collision finder for a group-2 scheme: for keys `k₁, k₂` and target `y`, invert
`E_{kᵢ}` at `y - κ(kᵢ)` and decode the key/input pairs into compression-function inputs. -/
def pgvGroup2FreeStartAdversary [AddCommGroup B] (v₀ : B) (s : PGVScheme) (k₁ k₂ y : B) :
    ProbOracleComp (Spec B B) ((B × B) × (B × B)) := do
  let x₁ ← ProbOracleComp.query (spec := Spec B B)
    (k₁, PermQuery.inverse (y - pgvGroup2Mask v₀ s k₁))
  let x₂ ← ProbOracleComp.query (spec := Spec B B)
    (k₂, PermQuery.inverse (y - pgvGroup2Mask v₀ s k₂))
  return (s.decode k₁ x₁, s.decode k₂ x₂)

/-- `pgvGroup2FreeStartAdversary` makes at most `2` ideal-cipher queries. -/
theorem isQueryBounded_pgvGroup2FreeStartAdversary [AddCommGroup B] (v₀ : B) (s : PGVScheme)
    (k₁ k₂ y : B) : (pgvGroup2FreeStartAdversary v₀ s k₁ k₂ y).IsQueryBounded 2 :=
  IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
    IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ => IsCostBounded.pure _ 0

/-- For a group-2 scheme, the compression function at `s.decode k x` is `E_k(x) + κ(k)`. -/
private theorem pgvCompress_decode_of_mem_pgvGroup2 [AddCommGroup B] {s : PGVScheme}
    (hs : s ∈ pgvGroup2) (v₀ : B) (E : B → Equiv.Perm B) (k x : B) :
    pgvCompress v₀ s E (s.decode k x) = E k x + pgvGroup2Mask v₀ s k := by
  obtain ⟨hk, hx⟩ := PGVScheme.decode_eval (isDecodable_of_mem_pgvGroup2 hs) v₀ k x
  obtain ⟨hkey, -, -, hc⟩ := (Finset.mem_filter.1 hs).2
  simp only [pgvCompress, pgvGroup2Mask, hk, hx]
  rcases hc with hc | hc
  · have hv : s.keyArg ≠ .v := by rcases hkey with h | h <;> simp [h]
    rw [hc]
    simp [hv, hk]
  · rw [hc]
    simp

/-- `pgvGroup2FreeStartAdversary` wins the free-start collision game with probability `1`. -/
theorem pgvGroup2FreeStartAdversary_wins [AddCommGroup B] [Fintype B] [DecidableEq B]
    {k₁ k₂ : B} (hk : k₁ ≠ k₂) (v₀ y : B) {s : PGVScheme} (hs : s ∈ pgvGroup2) :
    collisionGame (pgvCompress v₀ s) (pgvGroup2FreeStartAdversary v₀ s k₁ k₂ y) =
      PMF.pure true := by
  refine collisionGame_eq_pure_true (fun E =>
    (s.decode k₁ ((E k₁).symm (y - pgvGroup2Mask v₀ s k₁)),
      s.decode k₂ ((E k₂).symm (y - pgvGroup2Mask v₀ s k₂))))
    (fun E => by simp only [pgvGroup2FreeStartAdversary, icRun, interp_norm, rhl_inline,
      evalPerm_inverse]) fun E => ⟨fun h => hk ?_, by
      simp only [pgvCompress_decode_of_mem_pgvGroup2 hs, Equiv.apply_symm_apply, sub_add_cancel]⟩
  simpa only [(PGVScheme.decode_eval (isDecodable_of_mem_pgvGroup2 hs) v₀ _ _).1] using
    congrArg (fun p : B × B => s.keyArg.eval v₀ p.1 p.2) h

/-- **Group-2 free-start collisions** ([BlackRogawayShrimpton2002], Section 4, p. 9): over any
nontrivial finite additive commutative group (`[Nontrivial B]`), every group-2 compression function
has an explicit `2`-query collision finder winning the free-start collision game with probability
`1`. -/
theorem pgvGroup2_freeStart_broken [AddCommGroup B] [Fintype B] [DecidableEq B] [Nontrivial B]
    (v₀ : B) {s : PGVScheme} (hs : s ∈ pgvGroup2) :
    ∃ A : CollisionFinder B B, A.IsQueryBounded 2 ∧
      collisionGame (pgvCompress v₀ s) A = PMF.pure true := by
  obtain ⟨k₁, k₂, hk⟩ := exists_pair_ne B
  exact ⟨_, isQueryBounded_pgvGroup2FreeStartAdversary v₀ s k₁ k₂ 0,
    pgvGroup2FreeStartAdversary_wins hk v₀ 0 hs⟩

end Cslib.IdealCipher
