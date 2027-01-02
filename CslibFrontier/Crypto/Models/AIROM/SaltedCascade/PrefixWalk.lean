/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Defs
import CslibFrontier.Crypto.Models.AIROM.SaltedSlice
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Foundations.Data.Nat.Choose.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prefix-Tree BFS Walk and Collision-Avoidance Bounds for Salted Cascade

Internal helper module for `CslibFrontier.Crypto.Models.AIROM.SaltedCascade.Coupling`. Builds a
breadth-first edge list `bfsEdges L msgs` covering all nonempty prefixes of length at most `L` for
a list of messages `msgs`, defines the online collision-detection walk `checkCascade`, proves that
any `cascadeState` collision forces `checkCascade` to return `true`, and bounds its
`cylinderAcc` mass under any `BitFixingOracle`.
-/

namespace Cslib.Crypto.AIROM.SaltedCascade

open Cslib.Probability Cslib.ProbOracleComp
open scoped NNReal ENNReal Probability

/-! ### Key Projection for Inner Fixed Points -/

/-- Project an inner oracle coordinate `(a, Sum.inl (k, x))` to its chaining key `k` at salt `a`.
Outer coordinates `(a, Sum.inr _)` are excluded. -/
@[expose] public def badInKeys {Salt K M : Type} [DecidableEq Salt] [DecidableEq K]
    (fixed : Finset (OracleDom Salt K M)) (a : Salt) : Finset K :=
  fixed.biUnion fun d =>
    match d with
    | (a', Sum.inl (k, _)) => if a' = a then {k} else ∅
    | (_, Sum.inr _) => ∅

/-- Membership characterization for `badInKeys`. -/
public theorem mem_badInKeys_iff {Salt K M : Type} [DecidableEq Salt] [DecidableEq K]
    (fixed : Finset (OracleDom Salt K M)) (a : Salt) (k : K) :
    k ∈ badInKeys fixed a ↔ ∃ x : M, (a, Sum.inl (k, x)) ∈ fixed := by
  simp only [badInKeys, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a', ⟨k', x⟩ | _⟩, hmem, hk⟩
    · by_cases ha : a' = a
      · subst ha
        exact (Finset.mem_singleton.mp (by simpa using hk)) ▸ ⟨x, hmem⟩
      · simp [ha] at hk
    · simp at hk
  · rintro ⟨x, hmem⟩
    exact ⟨(a, Sum.inl (k, x)), hmem, by simp⟩

/-- Summing `(badInKeys fixed a).card` over all salts `a` is bounded by `fixed.card`. -/
public theorem sum_card_badInKeys_le {Salt K M : Type} [Fintype Salt] [DecidableEq Salt]
    [DecidableEq K] (fixed : Finset (OracleDom Salt K M)) :
    ∑ a : Salt, (badInKeys fixed a).card ≤ fixed.card := by
  let proj : OracleDom Salt K M → K := fun d => Sum.elim Prod.fst Prod.fst d.2
  have hsub (a : Salt) : badInKeys fixed a ⊆ (fixed.filter fun d => d.1 = a).image proj := by
    intro k hk
    obtain ⟨x, hx⟩ := (mem_badInKeys_iff fixed a k).mp hk
    exact Finset.mem_image.mpr ⟨(a, Sum.inl (k, x)), Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
  calc ∑ a : Salt, (badInKeys fixed a).card
      ≤ ∑ a : Salt, ((fixed.filter fun d => d.1 = a).image proj).card :=
        Finset.sum_le_sum fun a _ => Finset.card_le_card (hsub a)
    _ ≤ ∑ a : Salt, (fixed.filter fun d => d.1 = a).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = fixed.card := (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm

/-! ### Breadth-First Prefix Edge List -/

/-- Deduplicated breadth-first list of edges `(p, x)` whose extensions `p ++ [x]` are nonempty
prefixes of length at most `L` of messages in `msgs`, ordered by nondecreasing `p.length`. -/
@[expose] public def bfsEdges {M : Type} [DecidableEq M] (L : ℕ) (msgs : List (List M)) :
    List (List M × M) :=
  ((List.range L).flatMap fun i =>
    msgs.filterMap fun xs =>
      if h : i < xs.length then some (xs.take i, xs[i]) else none).dedup

private theorem bfsEdges_nodup {M : Type} [DecidableEq M] (L : ℕ) (msgs : List (List M)) :
    (bfsEdges L msgs).Nodup :=
  List.nodup_dedup _

private theorem mem_bfsEdges_iff {M : Type} [DecidableEq M] (L : ℕ) (msgs : List (List M))
    (e : List M × M) :
    e ∈ bfsEdges L msgs ↔
      ∃ xs ∈ msgs, ∃ i < L, ∃ h : i < xs.length, e = (xs.take i, xs[i]) := by
  simp only [bfsEdges, List.mem_dedup, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, xs, hxs, he⟩
    split_ifs at he with h
    exact ⟨xs, hxs, i, hi, h, (Option.some.inj he).symm⟩
  · rintro ⟨xs, hxs, i, hi, h, rfl⟩
    exact ⟨i, hi, xs, hxs, by simp [h]⟩

/-- `bfsEdges L msgs` has at most `msgs.length * L` edges. -/
public theorem bfsEdges_length_le {M : Type} [DecidableEq M] (L : ℕ) (msgs : List (List M)) :
    (bfsEdges L msgs).length ≤ msgs.length * L := by
  refine (List.dedup_sublist _).length_le.trans ?_
  rw [List.length_flatMap]
  calc ((List.range L).map fun i => (msgs.filterMap fun xs =>
          if h : i < xs.length then some (xs.take i, xs[i]) else none).length).sum
      ≤ ((List.range L).map fun _ => msgs.length).sum :=
        List.sum_le_sum fun _ _ => List.length_filterMap_le _ _
    _ = msgs.length * L := by simp [Nat.mul_comm]

private theorem bfsEdges_pairwise_length {M : Type} [DecidableEq M] (L : ℕ)
    (msgs : List (List M)) :
    (bfsEdges L msgs).Pairwise (fun e₁ e₂ => e₁.1.length ≤ e₂.1.length) := by
  have hlen {i : ℕ} {e : List M × M}
      (he : e ∈ msgs.filterMap fun xs =>
        if h : i < xs.length then some (xs.take i, xs[i]) else none) : e.1.length = i := by
    obtain ⟨xs, _, hxs⟩ := List.mem_filterMap.mp he
    split_ifs at hxs with h
    rw [← Option.some.inj hxs]
    simp [Nat.le_of_lt h]
  refine List.Pairwise.sublist (List.dedup_sublist _) (List.pairwise_flatMap.mpr ⟨?_, ?_⟩)
  · intro i _
    exact List.pairwise_iff_getElem.mpr fun a b ha hb _ => by
      rw [hlen (List.getElem_mem ha), hlen (List.getElem_mem hb)]
  · exact List.pairwise_lt_range.imp_of_mem fun _ _ hij _ h₁ _ h₂ => by
      rw [hlen h₁, hlen h₂]
      exact Nat.le_of_lt hij

private theorem bfsEdges_parent_mem {M : Type} [DecidableEq M] {L : ℕ} {msgs : List (List M)}
    {p p' : List M} {x x' : M} (he : (p, x) ∈ bfsEdges L msgs) (hp : p = p' ++ [x']) :
    (p', x') ∈ bfsEdges L msgs := by
  obtain ⟨xs, hxs, i, hiL, hi, heq⟩ := (mem_bfsEdges_iff L msgs (p, x)).mp he
  have hpi : xs.take i = p' ++ [x'] := (Prod.mk.inj heq).1.symm.trans hp
  have hilen : i = p'.length + 1 := by
    have hl := congrArg List.length hpi
    simp only [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), List.length_append,
      List.length_cons, List.length_nil] at hl
    exact hl
  refine (mem_bfsEdges_iff L msgs (p', x')).mpr ⟨xs, hxs, p'.length, by omega, by omega, ?_⟩
  have htake : xs.take p'.length = p' := by
    have h1 := congrArg (List.take p'.length) hpi
    rw [List.take_take, Nat.min_eq_left (by omega : p'.length ≤ i)] at h1
    simpa using h1
  have hget : xs[p'.length]'(by omega) = x' := by
    have hidx : p'.length < (xs.take i).length := by
      simp [hilen, show p'.length < xs.length by omega]
    simpa [List.getElem_take] using
      show (xs.take i)[p'.length]'hidx = (p' ++ [x'])[p'.length]'(by simp) by congr 1
  exact Prod.ext htake.symm hget.symm

private theorem bfsEdges_closed {M : Type} [DecidableEq M] (L : ℕ) (msgs : List (List M)) :
    ∀ e ∈ bfsEdges L msgs, e.1 ∈ ([[]] : List (List M)) ∨
      ∃ e' ∈ bfsEdges L msgs, e'.1.length < e.1.length ∧ e'.1 ++ [e'.2] = e.1 := by
  intro e he
  cases hrev : e.1.reverse with
  | nil => exact Or.inl (by simp [List.reverse_eq_nil_iff.mp hrev])
  | cons last initRev =>
    have hp : e.1 = initRev.reverse ++ [last] := by simpa using congrArg List.reverse hrev
    exact Or.inr ⟨(initRev.reverse, last), bfsEdges_parent_mem he hp, by simp [hp], hp.symm⟩

/-- Every message `xs` in `msgs` of length at most `L` is either empty or the extension
`e.1 ++ [e.2]` of an edge `e` in `bfsEdges L msgs`. -/
public theorem bfsEdges_covers {M : Type} [DecidableEq M] {L : ℕ} {msgs : List (List M)}
    {xs : List M} (hxs : xs ∈ msgs) (hlen : xs.length ≤ L) :
    xs = [] ∨ ∃ e ∈ bfsEdges L msgs, e.1 ++ [e.2] = xs := by
  cases hrev : xs.reverse with
  | nil => exact Or.inl (List.reverse_eq_nil_iff.mp hrev)
  | cons last initRev =>
    have hxs_eq : xs = initRev.reverse ++ [last] := by simpa using congrArg List.reverse hrev
    let i := initRev.reverse.length
    have hilen : xs.length = i + 1 := by simp [hxs_eq, i]
    exact Or.inr ⟨(xs.take i, xs[i]'(by omega)),
      (mem_bfsEdges_iff L msgs _).mpr ⟨xs, hxs, i, by omega, by omega, rfl⟩,
      by simp [hxs_eq, i]⟩

/-! ### Shared Step-Invariant Helpers for BFS Walk Inductions -/

private theorem head_parent_mem {M : Type} {p : List M} {x : M} {rest : List (List M × M)}
    {done : List (List M)}
    (hclosed : ∀ e ∈ (p, x) :: rest, e.1 ∈ done ∨
      ∃ e' ∈ (p, x) :: rest, e'.1.length < e.1.length ∧ e'.1 ++ [e'.2] = e.1)
    (hpw : ((p, x) :: rest).Pairwise fun e₁ e₂ => e₁.1.length ≤ e₂.1.length) : p ∈ done := by
  rcases hclosed (p, x) List.mem_cons_self with hp | ⟨e', he', hlt, _⟩
  · exact hp
  · rcases List.mem_cons.mp he' with rfl | hrest
    · exact absurd hlt (lt_irrefl _)
    · exact absurd ((List.pairwise_cons.mp hpw).1 e' hrest) (by omega)

private theorem step_disj_done {M : Type} {p : List M} {x : M} {rest : List (List M × M)}
    {done : List (List M)} (hnd : ((p, x) :: rest).Nodup)
    (hdisj : ∀ e ∈ (p, x) :: rest, e.1 ++ [e.2] ∉ done) :
    ∀ e ∈ rest, e.1 ++ [e.2] ∉ (p ++ [x]) :: done := by
  intro e he hmem
  rcases List.mem_cons.mp hmem with heq | hmem
  · have : e = (p, x) := Prod.ext (List.append_inj_left' heq rfl)
      (List.singleton_injective (List.append_inj_right' heq rfl))
    exact (List.nodup_cons.mp hnd).1 (this ▸ he)
  · exact hdisj e (List.mem_cons_of_mem _ he) hmem

private theorem step_closed {M : Type} {p : List M} {x : M} {rest : List (List M × M)}
    {done : List (List M)}
    (hclosed : ∀ e ∈ (p, x) :: rest, e.1 ∈ done ∨
      ∃ e' ∈ (p, x) :: rest, e'.1.length < e.1.length ∧ e'.1 ++ [e'.2] = e.1) :
    ∀ e ∈ rest, e.1 ∈ (p ++ [x]) :: done ∨
      ∃ e' ∈ rest, e'.1.length < e.1.length ∧ e'.1 ++ [e'.2] = e.1 := by
  intro e he
  rcases hclosed e (List.mem_cons_of_mem _ he) with hd | ⟨e', he', hlt, hpar⟩
  · exact Or.inl (List.mem_cons_of_mem _ hd)
  · rcases List.mem_cons.mp he' with rfl | hrest
    · exact Or.inl (hpar ▸ List.mem_cons_self)
    · exact Or.inr ⟨e', hrest, hlt, hpar⟩

private theorem step_update_mem {K M : Type} [DecidableEq K] [DecidableEq M]
    {p : List M} {x : M} {v : K} {done : List (List M)} {s : Finset K} {stMap : List M → K}
    (h : ∀ w ∈ done, stMap w ∈ s) (hnot : p ++ [x] ∉ done) :
    ∀ w ∈ (p ++ [x]) :: done, Function.update stMap (p ++ [x]) v w ∈ insert v s := by
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · simp
  · simp [show w ≠ p ++ [x] from fun he => hnot (he ▸ hw), h w hw]

private theorem step_inj {K M : Type} [DecidableEq M] {p : List M} {x : M} {v : K}
    {done : List (List M)} {seen : Finset K} {stMap : List M → K}
    (hseen : ∀ q ∈ done, stMap q ∈ seen)
    (hinj : ∀ q₁ ∈ done, ∀ q₂ ∈ done, stMap q₁ = stMap q₂ → q₁ = q₂)
    (hpx_not : p ++ [x] ∉ done) (hv : v ∉ seen) :
    ∀ q₁ ∈ (p ++ [x]) :: done, ∀ q₂ ∈ (p ++ [x]) :: done,
      Function.update stMap (p ++ [x]) v q₁ = Function.update stMap (p ++ [x]) v q₂ → q₁ = q₂ := by
  intro q₁ hq₁ q₂ hq₂ hst
  rcases List.mem_cons.mp hq₁ with rfl | hq₁ <;> rcases List.mem_cons.mp hq₂ with rfl | hq₂
  · rfl
  · have hne : q₂ ≠ p ++ [x] := fun h => hpx_not (h ▸ hq₂)
    simp only [Function.update_self, Function.update_of_ne hne] at hst
    exact absurd (hst ▸ hseen q₂ hq₂) hv
  · have hne : q₁ ≠ p ++ [x] := fun h => hpx_not (h ▸ hq₁)
    simp only [Function.update_self, Function.update_of_ne hne] at hst
    exact absurd (hst.symm ▸ hseen q₁ hq₁) hv
  · have hne₁ : q₁ ≠ p ++ [x] := fun h => hpx_not (h ▸ hq₁)
    have hne₂ : q₂ ≠ p ++ [x] := fun h => hpx_not (h ▸ hq₂)
    simp only [Function.update_of_ne hne₁, Function.update_of_ne hne₂] at hst
    exact hinj q₁ hq₁ q₂ hq₂ hst

/-! ### Collision-Detection Walk and Soundness -/

/-- Walk a BFS edge list querying `H(a, Sum.inl (stMap p, x))` and returning `true` upon any
collision with `seen`. -/
@[expose] public noncomputable def checkCascadeWalk {Salt K M : Type}
    [DecidableEq K] [DecidableEq M] (a : Salt) :
    List (List M × M) → Finset K → (List M → K) →
      ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool
  | [], _, _ => pure false
  | (p, x) :: rest, seen, stMap => do
    let v ← ProbOracleComp.query (a, Sum.inl (stMap p, x))
    if v ∈ seen then pure true
    else checkCascadeWalk a rest (insert v seen) (Function.update stMap (p ++ [x]) v)

/-- Sample `k1` uniformly and test whether `k1 ∈ S0` or `checkCascadeWalk` detects a collision on
`edges`. Returns `pure false` immediately when `edges` is empty. -/
@[expose] public noncomputable def checkCascade {Salt K M : Type}
    [Fintype K] [Nonempty K] [DecidableEq K] [DecidableEq M]
    (a : Salt) (S0 : Finset K) (edges : List (List M × M)) :
    ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool :=
  if edges.isEmpty then pure false
  else do
    let k1 ← ProbOracleComp.sample ($ᵗ K)
    if k1 ∈ S0 then pure true
    else checkCascadeWalk a edges (insert k1 S0) (fun _ => k1)

private theorem run_checkCascadeWalk_false_imp {Salt K M : Type}
    [DecidableEq K] [DecidableEq M] (H : OracleDom Salt K M → K) (a : Salt) (k1 : K) :
    ∀ (edges : List (List M × M)) (done : List (List M)) (seen : Finset K) (stMap : List M → K),
      edges.Nodup → (∀ p ∈ done, stMap p ∈ seen) → (∀ p ∈ done, stMap p = cascadeState H a k1 p) →
      (∀ p ∈ done, ∀ p' ∈ done, stMap p = stMap p' → p = p') →
      (∀ e ∈ edges, e.1 ++ [e.2] ∉ done) →
      (∀ e ∈ edges, e.1 ∈ done ∨
        ∃ e' ∈ edges, e'.1.length < e.1.length ∧ e'.1 ++ [e'.2] = e.1) →
      edges.Pairwise (fun e₁ e₂ => e₁.1.length ≤ e₂.1.length) →
      (checkCascadeWalk a edges seen stMap).run (fun q => pure (H q)) = pure false →
      ∀ m₁ m₂, (m₁ ∈ done ∨ ∃ e ∈ edges, e.1 ++ [e.2] = m₁) →
        (m₂ ∈ done ∨ ∃ e ∈ edges, e.1 ++ [e.2] = m₂) →
        cascadeState H a k1 m₁ = cascadeState H a k1 m₂ → m₁ = m₂
  | [], done, _, stMap, _, _, hagree, hinj, _, _, _, _, m₁, m₂, hm₁, hm₂, heq => by
    rcases hm₁ with h1 | ⟨_, h, _⟩
    · rcases hm₂ with h2 | ⟨_, h, _⟩
      · exact hinj m₁ h1 m₂ h2 (by rw [hagree m₁ h1, hagree m₂ h2, heq])
      · cases h
    · cases h
  | (p, x) :: rest, done, seen, stMap, hnd, hseen, hagree, hinj, hdisj, hclosed, hpw, hrun,
      m₁, m₂, hm₁, hm₂, heq => by
    have hpe : p ∈ done := head_parent_mem hclosed hpw
    simp only [checkCascadeWalk, run_bind, run_query, pure_bind] at hrun
    set v : K := H (a, Sum.inl (stMap p, x))
    by_cases hv : v ∈ seen
    · simp [hv] at hrun
    · simp only [hv, ↓reduceIte] at hrun
      have hpx_not : p ++ [x] ∉ done := hdisj (p, x) List.mem_cons_self
      have hlift {m : List M} (hm : m ∈ done ∨ ∃ e ∈ (p, x) :: rest, e.1 ++ [e.2] = m) :
          m ∈ (p ++ [x]) :: done ∨ ∃ e ∈ rest, e.1 ++ [e.2] = m := by
        rcases hm with h | ⟨e, he, hp'⟩
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · rcases List.mem_cons.mp he with rfl | hr
          · exact Or.inl (hp' ▸ List.mem_cons_self)
          · exact Or.inr ⟨e, hr, hp'⟩
      exact run_checkCascadeWalk_false_imp H a k1 rest ((p ++ [x]) :: done) (insert v seen)
        (Function.update stMap (p ++ [x]) v) (List.nodup_cons.mp hnd).2
        (step_update_mem hseen hpx_not)
        (fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq
          · simp [v, hagree p hpe]
          · simp [show q ≠ p ++ [x] from fun h => hpx_not (h ▸ hq), hagree q hq])
        (step_inj hseen hinj hpx_not hv) (step_disj_done hnd hdisj) (step_closed hclosed)
        (List.pairwise_cons.mp hpw).2 hrun m₁ m₂ (hlift hm₁) (hlift hm₂) heq

/-- If `msgs` contains two distinct bounded messages with colliding `cascadeState` at key `k1`,
then the `k1`-conditioned branch of `checkCascade a S0 (bfsEdges L msgs)` returns `true` with
probability `1`. -/
public theorem prob_checkCascade_eq_one_of_collision {Salt K M : Type}
    [DecidableEq K] [DecidableEq M]
    (H : OracleDom Salt K M → K) (a : Salt) (S0 : Finset K) {L : ℕ} {msgs : List (List M)}
    (hlen : ∀ m ∈ msgs, m.length ≤ L) :
    ∀ k1 : K, (∃ m₁ ∈ msgs, ∃ m₂ ∈ msgs,
      m₁ ≠ m₂ ∧ cascadeState H a k1 m₁ = cascadeState H a k1 m₂) →
      (if k1 ∈ S0 then (pure true : ProbComp Bool)
        else (checkCascadeWalk a (bfsEdges L msgs) (insert k1 S0) (fun _ => k1)).run
          (fun q => pure (H q))) = pure true := by
  intro k1 ⟨m₁, hm₁, m₂, hm₂, hne, heq⟩
  by_cases hk : k1 ∈ S0
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hdet : ∀ (es : List (List M × M)) (sn : Finset K) (sm : List M → K),
        ∃ b : Bool, (checkCascadeWalk a es sn sm).run (fun q => pure (H q)) = pure b := fun es => by
      induction es with
      | nil => exact fun _ _ => ⟨false, rfl⟩
      | cons e rest ih =>
        intro sn sm
        simp only [checkCascadeWalk, run_bind, run_query, pure_bind]
        split_ifs
        · exact ⟨true, rfl⟩
        · exact ih _ _
    obtain ⟨b, hb⟩ := hdet (bfsEdges L msgs) (insert k1 S0) (fun _ => k1)
    cases b with
    | true => exact hb
    | false =>
      have hcov (m : List M) (hm : m ∈ msgs) :
          m ∈ ([[]] : List (List M)) ∨ ∃ e ∈ bfsEdges L msgs, e.1 ++ [e.2] = m := by
        simpa [List.mem_singleton] using bfsEdges_covers hm (hlen m hm)
      exact absurd (run_checkCascadeWalk_false_imp H a k1 (bfsEdges L msgs) [[]] (insert k1 S0)
        (fun _ => k1) (bfsEdges_nodup L msgs) (fun _ _ => Finset.mem_insert_self k1 S0)
        (fun p hp => by
          rw [List.mem_singleton.mp hp]
          rfl)
        (fun p hp p' hp' _ => by rw [List.mem_singleton.mp hp, List.mem_singleton.mp hp'])
        (fun e _ => by simp) (bfsEdges_closed L msgs) (bfsEdges_pairwise_length L msgs) hb
        m₁ m₂ (hcov m₁ hm₁) (hcov m₂ hm₂) heq) hne

/-! ### `cylinderAcc` Upper Bound for `checkCascade` -/

private theorem cylinderAcc_ite_step_le {Salt K M : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] {P : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P)
    (J : Finset (OracleDom Salt K M)) (z : K → OracleDom Salt K M → K) (s : Finset K) (m : ℕ)
    (f : K → ProbOracleComp (fun _ : OracleDom Salt K M => K) Bool)
    (hterm : ∀ v : K, cylinderAcc O.toPMF J (z v) (f v) ≤
      ((if v ∈ s then (1 : ℝ) else
        (((m * (s.card + 1) + m.choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ))) *
        (1 / (Fintype.card K : ℝ) ^ J.card))) :
    ∑ v : K, cylinderAcc O.toPMF J (z v) (f v) ≤
      ((((m + 1) * s.card + (m + 1).choose 2 : ℕ) : ℝ)) *
        (1 / (Fintype.card K : ℝ) ^ J.card) := by
  have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  calc ∑ v : K, cylinderAcc O.toPMF J (z v) (f v)
      ≤ (∑ v : K, if v ∈ s then (1 : ℝ)
          else (((m * (s.card + 1) + m.choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ))) *
          (1 / (Fintype.card K : ℝ) ^ J.card) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun v _ => hterm v
    _ ≤ ((s.card : ℝ) + ((m * (s.card + 1) + m.choose 2 : ℕ) : ℝ)) *
          (1 / (Fintype.card K : ℝ) ^ J.card) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Fintype.sum_ite_mem_const s (1 : ℝ) _, mul_one, sub_mul, mul_div_cancel₀ _ hK_pos.ne']
        linarith [show (0 : ℝ) ≤ s.card *
          (((m * (s.card + 1) + m.choose 2 : ℕ) : ℝ) / Fintype.card K) by positivity]
    _ = _ := by
        rw [Nat.choose_two_succ]
        push_cast
        ring

private theorem cylinderAcc_checkCascadeWalk_le {Salt K M : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] {P : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P) (a : Salt) :
    ∀ (edges : List (List M × M)) (done : List (List M)) (doneEdges : List (List M × M))
      (J : Finset (OracleDom Salt K M)) (z : OracleDom Salt K M → K)
      (seen assigned : Finset K) (stMap : List M → K),
      Disjoint J O.fixed → badInKeys O.fixed a ⊆ seen → Disjoint assigned (badInKeys O.fixed a) →
      assigned ⊆ seen → (∀ q ∈ done, stMap q ∈ assigned) →
      (∀ q₁ ∈ done, ∀ q₂ ∈ done, stMap q₁ = stMap q₂ → q₁ = q₂) →
      (∀ e ∈ edges, e.1 ++ [e.2] ∉ done) → (∀ e ∈ edges, e ∉ doneEdges) → edges.Nodup →
      (∀ e ∈ edges, e.1 ∈ done ∨
        ∃ e' ∈ edges, e'.1.length < e.1.length ∧ e'.1 ++ [e'.2] = e.1) →
      edges.Pairwise (fun e₁ e₂ => e₁.1.length ≤ e₂.1.length) →
      (∀ u x, (a, Sum.inl (u, x)) ∈ J →
        (u ∈ seen ∧ u ∉ assigned) ∨ ∃ e ∈ doneEdges, e.1 ∈ done ∧ stMap e.1 = u ∧ e.2 = x) →
      cylinderAcc O.toPMF J z (checkCascadeWalk a edges seen stMap) ≤
        (((edges.length * seen.card + edges.length.choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ)) *
          (1 / (Fintype.card K : ℝ) ^ J.card)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [checkCascadeWalk]
  | (p, x) :: rest, done, doneEdges, J, z, seen, assigned, stMap,
      hJD, hbad, hdisjBad, hass, hmap, hinj, hdisj, hnotDE, hnd, hclosed, hpw, hJkeys => by
    have hp : p ∈ done := head_parent_mem hclosed hpw
    set q : OracleDom Salt K M := (a, Sum.inl (stMap p, x))
    have hq_not_fixed : q ∉ O.fixed := fun hq =>
      Finset.disjoint_left.mp hdisjBad (hmap p hp) ((mem_badInKeys_iff _ a _).mpr ⟨x, hq⟩)
    have hq_not_J : q ∉ J := fun hq =>
      (hJkeys (stMap p) x hq).elim (fun h => h.2 (hmap p hp)) fun ⟨⟨ep, ex⟩, he, he1, hst, hx⟩ => by
        cases hinj ep he1 p hp hst
        cases hx
        exact hnotDE (p, ex) List.mem_cons_self he
    change cylinderAcc O.toPMF J z (OracleComp.query (Sum.inr q) >>= _) ≤ _
    rw [cylinderAcc_split_coord O.toPMF z hq_not_J]
    have hJD' : Disjoint (insert q J) O.fixed := Finset.disjoint_insert_left.mpr ⟨hq_not_fixed, hJD⟩
    have hcard' : (insert q J).card = J.card + 1 := Finset.card_insert_of_notMem hq_not_J
    refine (cylinderAcc_ite_step_le O (insert q J) (Function.update z q) seen rest.length
      (fun v => if v ∈ seen then pure true
        else checkCascadeWalk a rest (insert v seen) (Function.update stMap (p ++ [x]) v))
      fun v => ?_).trans_eq (by
        rw [hcard', pow_succ, List.length_cons, Nat.choose_two_succ]
        have hK_pos : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
        push_cast
        field_simp [hK_pos.ne'])
    by_cases hv : v ∈ seen
    · simp only [hv, ↓reduceIte, cylinderAcc_pure_true, O.toPMF_cylinder_toReal hJD', hcard',
        one_mul, le_refl]
    · simp only [hv, ↓reduceIte]
      have hpx_not : p ++ [x] ∉ done := hdisj (p, x) List.mem_cons_self
      have hih := cylinderAcc_checkCascadeWalk_le O a rest ((p ++ [x]) :: done)
        ((p, x) :: doneEdges) (insert q J) (Function.update z q v)
        (insert v seen) (insert v assigned) (Function.update stMap (p ++ [x]) v)
        hJD' (hbad.trans (Finset.subset_insert v seen))
        (Finset.disjoint_insert_left.mpr ⟨fun h => hv (hbad h), hdisjBad⟩)
        (Finset.insert_subset_insert v hass) (step_update_mem hmap hpx_not)
        (step_inj (fun w hw => hass (hmap w hw)) hinj hpx_not hv) (step_disj_done hnd hdisj)
        (fun e he h => (List.mem_cons.mp h).elim (fun h => (List.nodup_cons.mp hnd).1 (h ▸ he))
          (hnotDE e (List.mem_cons_of_mem _ he)))
        (List.nodup_cons.mp hnd).2 (step_closed hclosed) (List.pairwise_cons.mp hpw).2
        fun u x' hm => (Finset.mem_insert.mp hm).elim
          (fun he => by
            obtain ⟨hu, hx'⟩ := Prod.mk.inj (Sum.inl.inj (Prod.mk.inj he).2)
            exact Or.inr ⟨(p, x), List.mem_cons_self, List.mem_cons_of_mem _ hp,
              by simp [hu], hx'.symm⟩)
          fun hm => (hJkeys u x' hm).elim
            (fun ⟨hu, hna⟩ => Or.inl ⟨Finset.mem_insert_of_mem hu,
              fun h => (Finset.mem_insert.mp h).elim (fun h => hv (h ▸ hu)) hna⟩)
            (fun ⟨e, he, he1, hst, hx'⟩ => Or.inr ⟨e, List.mem_cons_of_mem _ he,
              List.mem_cons_of_mem _ he1,
              by simp [show e.1 ≠ p ++ [x] from fun h => hpx_not (h ▸ he1), hst], hx'⟩)
      simpa [Finset.card_insert_of_notMem hv, hcard'] using hih

/-- `cylinderAcc` upper bound on `checkCascade` for any BFS edge list covering `msgs`, given that
every inner key fixed in `O.fixed` or queried in `J` lies in `S0`. -/
public theorem cylinderAcc_checkCascade_le {Salt K M : Type}
    [Fintype Salt] [DecidableEq Salt] [Fintype K] [Nonempty K] [DecidableEq K]
    [Fintype M] [DecidableEq M] {P : ℕ} (O : BitFixingOracle (OracleDom Salt K M) K P) (a : Salt)
    (L : ℕ) (msgs : List (List M)) (J : Finset (OracleDom Salt K M)) (z : OracleDom Salt K M → K)
    (S0 : Finset K) (hJD : Disjoint J O.fixed) (hbad : badInKeys O.fixed a ⊆ S0)
    (hJkeys : ∀ u x, (a, Sum.inl (u, x)) ∈ J → u ∈ S0) :
    let edges := bfsEdges L msgs
    cylinderAcc O.toPMF J z (checkCascade a S0 edges) ≤
      (((edges.length + 1) * S0.card + (edges.length + 1).choose 2 : ℕ) : ℝ) /
        (Fintype.card K : ℝ) * (1 / (Fintype.card K : ℝ) ^ J.card) := by
  intro edges
  unfold checkCascade
  by_cases hempty : edges.isEmpty
  · simp only [hempty, ↓reduceIte, cylinderAcc_pure_false]
    positivity
  · simp only [hempty, Bool.false_eq_true, ↓reduceIte, cylinderAcc_sample_unif_eq]
    have hsum := cylinderAcc_ite_step_le O J (fun _ => z) S0 edges.length
      (fun k1 => if k1 ∈ S0 then pure true
        else checkCascadeWalk a edges (insert k1 S0) (fun _ => k1)) fun k1 => by
      by_cases hk : k1 ∈ S0
      · simp only [hk, ↓reduceIte, cylinderAcc_pure_true, O.toPMF_cylinder_toReal hJD, one_mul,
          le_refl]
      · simp only [hk, ↓reduceIte]
        simpa [Finset.card_insert_of_notMem hk] using
          cylinderAcc_checkCascadeWalk_le O a edges [[]] [] J z (insert k1 S0) {k1} (fun _ => k1)
            hJD (hbad.trans (Finset.subset_insert k1 S0))
            (Finset.disjoint_singleton_left.mpr fun h => hk (hbad h))
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self k1 S0))
            (fun _ _ => Finset.mem_singleton_self k1)
            (fun q₁ hq₁ q₂ hq₂ _ => by rw [List.mem_singleton.mp hq₁, List.mem_singleton.mp hq₂])
            (fun _ _ => by simp) (fun _ _ h => by cases h) (bfsEdges_nodup L msgs)
            (bfsEdges_closed L msgs) (bfsEdges_pairwise_length L msgs)
            (fun u x h => Or.inl ⟨Finset.mem_insert_of_mem (hJkeys u x h),
              fun h' => hk ((Finset.mem_singleton.mp h') ▸ hJkeys u x h)⟩)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end Cslib.Crypto.AIROM.SaltedCascade
