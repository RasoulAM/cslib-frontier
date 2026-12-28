/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Collect
meta import CslibFrontier.Languages.LambdaCalculus.HindleyMilner.Collect

/-!
# Shared HM signatures and validated static routing

Check aliasing in a compacted type, fresh relocation between uses, small
end-to-end calls of the minimum-writing program (including the source-order
transfer from the last successful solve), and strict backward-only `.fvar`
validation in `RoundTable.network`.
-/

-- No public fixtures.
set_option linter.privateModule false
-- These checks execute the table operations and solver.
set_option linter.hashCommand false

namespace CslibFrontierTests.HindleyMilnerGraph

open Cslib.LambdaCalculus.HindleyMilner

-- Only rows 1 and 4 are live. Both children precede the root.
private def padded : Signature :=
  ⟨5, 4, fun i => if i = 4 then some (1, 1) else none⟩

private def identityShape (s : Signature) : Bool :=
  match s.edges s.root with
  | some (i, j) => s.size == 2 && i == j && (s.edges i).isNone
  | none => false

#guard identityShape padded.trim && padded.trim.root.val == 1

-- The first job is an identity. The second applies two fresh copies of its
-- signature. Each copy has one leaf and two edges to it. The two occurrences
-- refer to different roots, and the first job still refers to its own binder.
private def placed : Bool :=
  let rs : List Region := [.abs (.bvar 0), .app (.fvar 0) (.fvar 0)]
  let saved := RoundTable.savedTable 1 (fun _ : Fin 1 => padded)
  let rows := RoundTable.batchRows 1 rs (RoundTable.slotAt saved)
  match rows.toList with
  | [.abs body, .bound param, .arrow a b, .bound x, .arrow c d, .bound y,
      .app fn arg, .bound left, .bound right] =>
    body.val == 1 && param.val == 0 &&
    a == b && b == x && x.val == 3 && c == d && d == y && y.val == 5 &&
    fn.val == 7 && arg.val == 8 && left.val == 2 && right.val == 4 &&
    (List.ofFn (RoundTable.jobRoot 1 rs)).map Fin.val == [0, 12]
  | _ => false

#guard placed
#guard (Batch.annotate Kernel.minCrcw 0 (.var 0)).isNone

-- A scoped type error must return a measured rejection with no labels.
#guard (Batch.annotate Kernel.minCrcw 0 (.lam (.app (.var 0) (.var 0)))).any fun out =>
  match out.inference.result.answer.verdict with
  | .rejected => out.labels.isNone
  | _ => false

private def firstProjection (s : Signature) : Bool :=
  match s.edges s.root with
  | some (x, body) =>
    match s.edges body with
    | some (y, z) => x == z && x != y && (s.edges x).isNone && (s.edges y).isNone
    | none => false
  | none => false

private def arrowAt (labels : Batch.Labels) (parent dom cod : ℕ) : Bool :=
  (labels.read parent).any fun s =>
    (s.edges s.root).any fun (x, y) =>
      some x.val == labels.label dom && some y.val == labels.label cod

-- For λx. let y = λz. x in y the saved y takes x as an extra argument.
-- The lambda in the definition has distinct argument and result types.
-- The occurrence of x and the captured argument share a single vertex.
private def order (labels : Batch.Labels) : Bool :=
  let name := labels.label
  (List.range 8).all (fun i => (labels.read i).isSome) &&
    arrowAt labels 0 1 2 && arrowAt labels 3 6 4 && arrowAt labels 4 5 6 &&
    name 0 != name 3 && name 2 == name 7 && name 5 != name 6 &&
    (name 8).isNone && labels.usage.time == 5 && labels.usage.work == 33

-- The saved signature needs two arrows and two distinct leaves. The first
-- slot is too small. Charge both invocations and the final transfer.
private def doubled : Bool :=
  let term := Expr.lam (.letE (.lam (.var 1)) (.var 0))
  match Batch.annotate Kernel.minCrcw 0 term with
  | none => false
  | some out =>
    let res := out.inference
    match res.result.answer.verdict with
    | .complete s =>
      let views := res.result.views
      res.last == 1 && res.used.time > res.result.answer.usage.time &&
        res.used.work > res.result.answer.usage.work && firstProjection s &&
        (views.scheme 0 1).any (fun g => firstProjection g.graph) &&
        (views.saved 1).isNone && out.labels.any order &&
        out.usage.time == res.used.time + 5 && out.usage.work == res.used.work + 33
    | _ => false

#guard doubled

section RegressionWitnesses

open Cslib.LambdaCalculus.LocallyNameless.Stlc
open Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph

-- Row 0 is a root leaf; unreachable row 1 carries a self-loop `1 ↦ (1, 1)`.
private def unreachableSelfLoopSig : Signature where
  size := 2
  root := ⟨0, by decide⟩
  edges i := if i.val = 1 then some (⟨1, by decide⟩, ⟨1, by decide⟩) else none

-- Reachable subgraph `{0, 1}` is `∀ α. α → α`; unreachable row 2 carries a self-loop.
private def idWithUnreachableCycleSig : Signature where
  size := 3
  root := ⟨0, by decide⟩
  edges i :=
    if i.val = 0 then some (⟨1, by decide⟩, ⟨1, by decide⟩)
    else if i.val = 2 then some (⟨2, by decide⟩, ⟨2, by decide⟩)
    else none

example :
    ¬ unreachableSelfLoopSig.Reachable ⟨1, by decide⟩ ∧
    unreachableSelfLoopSig.trim.size = 1 ∧
    (∀ {Base X : Type} (a : Mono Base X), unreachableSelfLoopSig.Admits a) ∧
    (∀ {Base X : Type} (a : Mono Base X),
      unreachableSelfLoopSig.Admits a ↔ unreachableSelfLoopSig.trim.Admits a) := by
  have hreach0 : ∀ i, unreachableSelfLoopSig.Reachable i → i = ⟨0, by decide⟩ := by
    intro i hi
    induction hi with
    | root => rfl
    | child _ he _ ih =>
      rw [ih] at he
      simp [unreachableSelfLoopSig] at he
  have hnr1 : ¬ unreachableSelfLoopSig.Reachable ⟨1, by decide⟩ := fun h => by
    have := hreach0 _ h
    cases this
  have htsize : unreachableSelfLoopSig.trim.size = 1 := by
    rw [unreachableSelfLoopSig.trim_size_eq]
    refine le_antisymm ?_ ?_
    · exact unreachableSelfLoopSig.visible_nodup.length_le_of_subset
        (l₂ := [⟨0, by decide⟩]) fun i hi =>
          List.mem_singleton.mpr (hreach0 i ((unreachableSelfLoopSig.visible_iff i).mp hi))
    · have hmem : (⟨0, by decide⟩ : Fin unreachableSelfLoopSig.size) ∈
          unreachableSelfLoopSig.visible :=
        (unreachableSelfLoopSig.visible_iff _).mpr .root
      exact List.length_pos_of_mem hmem
  have hadm : ∀ {Base X : Type} (a : Mono Base X), unreachableSelfLoopSig.Admits a := by
    intro Base X a
    have hgen : unreachableSelfLoopSig.Generic (Base := Base)
        (fun _ => unknown ⟨0, by decide⟩) := by
      refine ⟨fun i hi _ _ he => ?_, fun i hi _ => ?_⟩
      · rw [hreach0 i hi] at he
        simp [unreachableSelfLoopSig] at he
      · rw [hreach0 i hi]
    exact (Signature.admits_iff_of_generic hgen).mpr ⟨fun _ => a, rfl⟩
  exact ⟨hnr1, htsize, hadm, fun _ => Signature.trim_admits_iff.symm⟩

example :
    ¬ idWithUnreachableCycleSig.Reachable ⟨2, by decide⟩ ∧
    (∀ {Base X : Type} (a : Mono Base X), idWithUnreachableCycleSig.Admits (.arrow a a)) ∧
    ¬ idWithUnreachableCycleSig.Admits (.base (.inl ()) : Mono Unit Unit) ∧
    (∀ {Base X : Type} (a : Mono Base X),
      idWithUnreachableCycleSig.Admits a ↔ idWithUnreachableCycleSig.trim.Admits a) := by
  have hreach01 : ∀ i, idWithUnreachableCycleSig.Reachable i → i.val < 2 := by
    intro i hi
    induction hi with
    | root => decide
    | @child x _ _ _ _ he ch ih =>
      have hx2 : x.val ≠ 2 := by omega
      by_cases hx0 : x.val = 0
      · simp only [idWithUnreachableCycleSig, hx0, ↓reduceIte, Option.some.injEq] at he
        rcases he with ⟨rfl, rfl⟩
        rcases ch with rfl | rfl <;> decide
      · simp [idWithUnreachableCycleSig, hx0, hx2] at he
  have hnr2 : ¬ idWithUnreachableCycleSig.Reachable ⟨2, by decide⟩ := fun h => by
    exact absurd (hreach01 _ h) (by decide)
  have harr : ∀ {Base X : Type} (a : Mono Base X),
      idWithUnreachableCycleSig.Admits (.arrow a a) := by
    intro Base X a
    refine ⟨fun i => if i.val = 0 then .arrow a a else a, fun i hi j k he => ?_, rfl⟩
    have hi2 : i.val ≠ 2 := by have := hreach01 i hi; omega
    by_cases h0 : i.val = 0
    · simp only [idWithUnreachableCycleSig, h0, ↓reduceIte, Option.some.injEq] at he
      rcases he with ⟨rfl, rfl⟩
      simp [h0]
    · simp [idWithUnreachableCycleSig, h0, hi2] at he
  have hnbase : ¬ idWithUnreachableCycleSig.Admits (.base (.inl ()) : Mono Unit Unit) := by
    rintro ⟨τ, hholds, hrt⟩
    have h0 := hholds ⟨0, by decide⟩ .root ⟨1, by decide⟩ ⟨1, by decide⟩ rfl
    change τ ⟨0, by decide⟩ = _ at hrt
    rw [hrt] at h0
    cases h0
  exact ⟨hnr2, harr, hnbase, fun _ => Signature.trim_admits_iff.symm⟩

private def twoExpr : Expr := .lam (.lam (.app (.var 1) (.app (.var 1) (.var 0))))
private def kExpr : Expr := .lam (.lam (.var 1))
private def untypableTwoK : Expr := .letE twoExpr (.app (.var 0) kExpr)

private def twoPrincipalSig : Signature where
  size := 3
  root := ⟨0, by decide⟩
  edges i :=
    if i.val = 0 then some (⟨1, by decide⟩, ⟨1, by decide⟩)
    else if i.val = 1 then some (⟨2, by decide⟩, ⟨2, by decide⟩)
    else none

#guard (Batch.annotate Kernel.minCrcw 0 untypableTwoK).any fun out =>
  match out.inference.result.answer.verdict with
  | .rejected => out.labels.isNone
  | _ => false

private theorem twoPrincipalSig_trim_size : twoPrincipalSig.trim.size = 3 := by
  refine le_antisymm twoPrincipalSig.trim_size_le ?_
  rw [twoPrincipalSig.trim_size_eq]
  have hsub : List.finRange twoPrincipalSig.size ⊆ twoPrincipalSig.visible := by
    intro i _
    rw [twoPrincipalSig.visible_iff]
    have h1 : twoPrincipalSig.Reachable ⟨1, by decide⟩ :=
      .child .root (show twoPrincipalSig.edges ⟨0, by decide⟩ = _ from rfl) (.inl rfl)
    have h2 : twoPrincipalSig.Reachable ⟨2, by decide⟩ :=
      .child h1 (show twoPrincipalSig.edges ⟨1, by decide⟩ = _ from rfl) (.inl rfl)
    match i with
    | ⟨0, _⟩ => exact .root
    | ⟨1, _⟩ => exact h1
    | ⟨2, _⟩ => exact h2
  have hle := (List.nodup_finRange twoPrincipalSig.size).length_le_of_subset hsub
  rw [List.length_finRange] at hle
  exact hle

example :
    ∃ p : Plan,
      plan 0 untypableTwoK = some p ∧
      p.levels 0 = 2 ∧
      let answers : Fin (p.jobs 0).length → Signature := fun _ => twoPrincipalSig
      let table₁ := RoundTable.slotAt (RoundTable.savedTable 1 answers)
      table₁ 0 = Slot.reject 1 ∧
      (∀ a : Mono Unit Unit,
        ¬ (table₁ 0).signature.Admits a ∧
        ¬ RoundTable.Possible table₁ ((p.jobs 0).get (p.lastIndex 0)) a) ∧
      ∀ {M w waves : ℕ} {layout : InferenceLayout (p.rowCount 0 1) M}
        {mem : Cslib.PRAM.Memory M w},
        InferenceResult layout Unit (RoundTable.batchRows 1 (p.jobs 0) table₁).get mem waves →
        ¬ layout.Accepts mem ∧
        output layout mem (RoundTable.jobRoot 1 (p.jobs 0) (p.lastIndex 0)) = none := by
  let p : Plan :=
    ⟨[.abs (.abs (.app (.bvar 1) (.app (.bvar 1) (.bvar 0))))],
     Region.check (.fvar 0) (.app (.fvar 0) (.abs (.abs (.bvar 1))))⟩
  have hplan : plan 0 untypableTwoK = some p := rfl
  have hlevels : p.levels 0 = 2 := by decide
  let answers : Fin (p.jobs 0).length → Signature := fun _ => twoPrincipalSig
  let table₁ := RoundTable.slotAt (RoundTable.savedTable 1 answers)
  have h0lt : 0 < (p.jobs 0).length := by simp [Plan.jobs, p]
  have hov : 1 + 1 < (answers ⟨0, h0lt⟩).trim.size := by
    simp [answers, twoPrincipalSig_trim_size]
  have htab0 : table₁ 0 = Slot.reject 1 := RoundTable.savedTable_of_overflow 1 answers h0lt hov
  have hnadm : ∀ a : Mono Unit Unit, ¬ (table₁ 0).signature.Admits a :=
    RoundTable.savedTable_not_admits_of_overflow 1 answers h0lt hov
  have hnposs : ∀ a : Mono Unit Unit,
      ¬ RoundTable.Possible table₁ ((p.jobs 0).get (p.lastIndex 0)) a := by
    intro a ⟨ts, hts, _⟩
    have hlast : (p.jobs 0).get (p.lastIndex 0) = p.root := by
      simp [Plan.jobs, Plan.lastIndex, Region.abstract, p]
    rw [hlast, RoundTable.inputs_iff] at hts
    change List.Forall₂ (fun i t => (table₁ i).signature.Admits t) [0, 0] ts at hts
    cases hts with
    | cons hhead _ => exact hnadm _ hhead
  refine ⟨p, hplan, hlevels, htab0, fun a => ⟨hnadm a, hnposs a⟩, ?_⟩
  intro M w waves layout mem res
  have hnacc : ¬ layout.Accepts mem := by
    intro hacc
    obtain ⟨v, _⟩ := RoundTable.valid_batch 1 (Plan.ordered_jobs (plan_ordered hplan)) table₁
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
      ((output_isSome_iff (v.result (p.lastIndex 0))).mpr hacc)
    obtain ⟨τ, hgen⟩ := output_generic res hs
    have hadm : s.Admits ((τ s.root).subst fun _ => unknown ()) :=
      (Signature.admits_iff hgen).mpr ⟨fun _ => unknown (), rfl⟩
    exact hnposs _ ((v.at_job res hacc (p.lastIndex 0)).mp ⟨s, hs, hadm⟩)
  exact ⟨hnacc, by simp [output, hnacc]⟩

example :
    (∀ {Base X : Type} {b m i : ℕ} (slots : Vector (Slot b) m) (_ : m ≤ i) (a : Mono Base X),
      RoundTable.slotAt slots i = Slot.reject b ∧
        ¬ (RoundTable.slotAt slots i).signature.Admits a) ∧
    ∀ {Base X : Type} (b : ℕ) (table : ℕ → Slot b) (r : Region),
      r = .bvar 0 ∨ r = .app (.bvar 0) (.fvar 0) →
      ¬ r.Scoped 0 1 ∧
      (∀ τ : Fin (2 * RoundTable.size b r) → Mono Base X,
        ¬ ∀ i, (((RoundTable.template b r).rows i).constraint i).Holds τ) ∧
      (∀ τ : Fin (2 * RoundTable.size b r) → Mono Base X,
        ¬ ∀ i, (((RoundTable.refresh table r).rows i).constraint i).Holds τ) := by
  refine ⟨fun slots hmi a =>
    ⟨RoundTable.slotAt_of_le slots hmi, RoundTable.slotAt_not_admits_of_le slots hmi a⟩, ?_⟩
  intro Base X b table r hr
  rcases hr with rfl | rfl
  · exact ⟨by simp [Region.Scoped],
      RoundTable.template_unsat_of_not_lcAt b (by decide),
      RoundTable.refresh_unsat_of_not_lcAt table (by decide)⟩
  · exact ⟨by simp [Region.Scoped],
      RoundTable.template_unsat_of_not_lcAt b (by decide),
      RoundTable.refresh_unsat_of_not_lcAt table (by decide)⟩

end RegressionWitnesses

section RoutingRegressionWitnesses

open Cslib.PRAM
open Cslib.LambdaCalculus.LocallyNameless.Stlc

-- Out-of-bounds, self, and forward `.fvar` references must be rejected (`none`).
private def rsHijack : List Region := [.fvar 99, .abs (.bvar 0)]
private def rsSelf : List Region := [.fvar 99]
private def rsSelfZero : List Region := [.fvar 0]
private def rsForward : List Region := [.fvar 1, .abs (.bvar 0)]
private def rsBackward : List Region := [.abs (.bvar 0), .fvar 0]

#guard (RoundTable.network 1 rsHijack ⟨1, by decide⟩).isNone
#guard (RoundTable.network 0 rsSelf ⟨0, by decide⟩).isNone
#guard (RoundTable.network 0 rsSelfZero ⟨0, by decide⟩).isNone
#guard (RoundTable.network 1 rsForward ⟨1, by decide⟩).isNone
#guard (RoundTable.network 1 rsBackward ⟨1, by decide⟩).isSome

-- Malformed plans with non-backward `.fvar` wires fail closed before PRAM execution.
#guard (Batch.run Kernel.minCrcw 0 1 ⟨[.fvar 99], .abs (.bvar 0)⟩).isNone
#guard (Batch.run Kernel.minCrcw 0 1 ⟨[.fvar 0], .abs (.bvar 0)⟩).isNone
#guard (Batch.run Kernel.minCrcw 0 1 ⟨[.fvar 1, .abs (.bvar 0)], .abs (.bvar 0)⟩).isNone
#guard (Batch.run Kernel.minCrcw 0 1 ⟨[.abs (.bvar 0)], .fvar 0⟩).isSome
#guard (Batch.inspect Kernel.minCrcw 0 1 ⟨[.fvar 99], .abs (.bvar 0)⟩).isNone
#guard (Batch.inspect Kernel.minCrcw 0 1 ⟨[.fvar 0], .abs (.bvar 0)⟩).isNone
#guard (Batch.inspect Kernel.minCrcw 0 1 ⟨[.fvar 1, .abs (.bvar 0)], .abs (.bvar 0)⟩).isNone
#guard (Batch.inspect Kernel.minCrcw 0 1 ⟨[.abs (.bvar 0)], .fvar 0⟩).isSome

example : RoundTable.network 1 rsHijack ⟨1, by decide⟩ = none := by
  rw [← Option.not_isSome_iff_eq_none, RoundTable.network_isSome_iff]
  exact fun h => absurd (h ⟨0, by decide⟩ 99 (by simp [rsHijack, Region.reads])) (by decide)

example : RoundTable.network 0 rsSelf ⟨0, by decide⟩ = none := by
  rw [← Option.not_isSome_iff_eq_none, RoundTable.network_isSome_iff]
  exact fun h => absurd (h ⟨0, by decide⟩ 99 (by simp [rsSelf, Region.reads])) (by decide)

example : RoundTable.network 0 rsSelfZero ⟨0, by decide⟩ = none := by
  rw [← Option.not_isSome_iff_eq_none, RoundTable.network_isSome_iff]
  exact fun h => absurd (h ⟨0, by decide⟩ 0 (by simp [rsSelfZero, Region.reads])) (by decide)

example : RoundTable.network 1 rsForward ⟨1, by decide⟩ = none := by
  rw [← Option.not_isSome_iff_eq_none, RoundTable.network_isSome_iff]
  exact fun h => absurd (h ⟨0, by decide⟩ 1 (by simp [rsForward, Region.reads])) (by decide)

private theorem rsBackward_ordered : Plan.Each (Region.Scoped 0) 0 rsBackward := by
  dsimp only [rsBackward]
  rw [Plan.each_cons, Plan.each_cons]
  refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, ?_⟩
  intro i r h
  cases h

example : ((RoundTable.network 1 rsBackward ⟨1, by decide⟩).get
    (Option.isSome_iff_exists.mpr
      (RoundTable.exists_network ⟨1, by decide⟩ rsBackward_ordered))).last =
    ⟨1, by decide⟩ :=
  RoundTable.network_last (Option.some_get _).symm

-- Valid backward DAG `[λx. x, .fvar 0]` builds a valid wiring, preserves backward-only
-- wire sources, refreshes rows accurately, and advances `Wiring.tick` across both levels.
example :
    ∃ net, RoundTable.network 1 rsBackward ⟨1, by decide⟩ = some net ∧
      net.last = ⟨1, by decide⟩ ∧
      net.Realizes rsBackward (RoundTable.input 1 rsBackward).get ∧
      (∀ i w, net.route i = some w → w.source.val < (net.owner i).val) ∧
      (∀ (table : ℕ → Slot 1),
        net.rows (RoundTable.input 1 rsBackward).get table =
          (RoundTable.join 1 rsBackward
            (fun j => RoundTable.refresh table (rsBackward.get j))).get) ∧
      (∀ {M w P k : ℕ} (flags : Block rsBackward.length M)
        (scan work : Block (RoundTable.volume 1 rsBackward) M) (mem : Memory M w),
        RoundTable.volume 1 rsBackward ≤ P → M ≤ 2 ^ w →
        Disjoint (Set.range scan.cell) (Set.range work.cell) →
        Wiring.Pending rsBackward k flags mem → ∀ (rule : WriteRule),
        (net.tick flags scan work : Program P).FramedSpec rule mem
          (Set.range scan.cell ∪ Set.range work.cell ∪ Set.range flags.cell)
          (Wiring.tickLimit rsBackward.length (RoundTable.volume 1 rsBackward) M)
          (Wiring.Pending rsBackward (k + 1) flags)) := by
  obtain ⟨net, hn⟩ := RoundTable.exists_network (b := 1) ⟨1, by decide⟩ rsBackward_ordered
  refine ⟨net, hn, RoundTable.network_last hn,
    RoundTable.realizes rsBackward_ordered hn, fun _ _ hw => RoundTable.source_lt_owner hn hw,
    RoundTable.update_rows hn, ?_⟩
  intro M w P k flags scan work mem lanes width apart old rule
  exact Wiring.tick_spec rsBackward_ordered (RoundTable.realizes rsBackward_ordered hn)
    lanes width apart old rule

-- Hypothesis-tightness witness: `ord : Plan.Each (Region.Scoped 0) 0 rs` cannot be dropped
-- from `RoundTable.realizes` even when `RoundTable.network` succeeds (`[.bvar 0]` has no
-- `.fvar` reads so routing succeeds, yet loose `.bvar 0` has no valid locally closed layout).
private def rsLooseBvar : List Region := [.bvar 0]

example :
    ∃ net, RoundTable.network 0 rsLooseBvar ⟨0, by decide⟩ = some net ∧
      ¬ net.Realizes rsLooseBvar (RoundTable.input 0 rsLooseBvar).get := by
  have his : (RoundTable.network 0 rsLooseBvar ⟨0, by decide⟩).isSome := by
    rw [RoundTable.network_isSome_iff]
    intro j id hid
    have hjlt : j.val < 1 := by simpa only [rsLooseBvar, List.length_singleton] using j.isLt
    have hj : j = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp hjlt)
    subst hj
    cases hid
  obtain ⟨net, hn⟩ := Option.isSome_iff_exists.mp his
  refine ⟨net, hn, fun hreal => ?_⟩
  obtain ⟨v, _⟩ := hreal.valid (fun _ => Slot.blank 0)
  cases (v.job ⟨0, by decide⟩).layout.src with
  | bound lookup _ => cases lookup

end RoutingRegressionWitnesses

end CslibFrontierTests.HindleyMilnerGraph
