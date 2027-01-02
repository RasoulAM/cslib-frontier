/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ChomskyNormalForm

import CslibFrontier.Computability.Languages.ControlledGrammar.Basic
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Proper context-free grammars and Chomsky normal form without `ε`-rules

Following [Autebert, Berstel and Boasson, Section 1.1][AutebertBerstelBoasson1997], a context-free
grammar is *proper* when it contains neither `ε`-rules (`A → ε`) nor unit rules (`A → B` with `B`
a nonterminal). Equivalently, every rule's right-hand side is either a single terminal or has
length at least `2`. Every derivation in a proper grammar is non-shrinking, so a proper grammar
never generates the empty word `ε`.

This module provides:

1. `Cslib.ForMathlib.ContextFreeGrammar.IsProper`, its length-monotonicity and empty-word
   consequences, and the characterization `Cslib.ChomskyNormalFormGrammar.isProper_toCFG_iff`
   (`Cslib.ForMathlib.ContextFreeGrammar.IsProper G.toCFG ↔ G.nilRule = false`).
2. Effective elimination of `ε`-rules (`Cslib.ForMathlib.ContextFreeGrammar.elimNil`) and unit
   rules (`Cslib.ForMathlib.ContextFreeGrammar.elimUnit`), whose composition
   `Cslib.ForMathlib.ContextFreeGrammar.toProper` turns any context-free grammar `g` into a proper
   grammar generating `g.language \ {[]}` (and hence equivalent to `g` whenever `[] ∉ g.language`).
3. An effective one-pass conversion `Cslib.properRulesToCNF` from a proper list of context-free
   rules into a `ChomskyNormalFormGrammar` with `nilRule = false` (isolating terminals in rules of
   length `≥ 2` and binarizing rules of length `≥ 3` using index-tagged nonterminals in `Type`,
   preserving full universe polymorphism in the terminal alphabet `T`), yielding
   `Cslib.ForMathlib.ContextFreeGrammar.exists_cnf_of_isProper`.

## Main definitions

* `Cslib.ForMathlib.ContextFreeGrammar.IsProper`: no `ε`-rules and no unit rules.
* `Cslib.ForMathlib.ContextFreeGrammar.elimNil`, `Cslib.ForMathlib.ContextFreeGrammar.elimUnit`,
  `Cslib.ForMathlib.ContextFreeGrammar.toProper`: effective removal of `ε`-rules and unit rules.
* `Cslib.ForMathlib.ContextFreeGrammar.nullableNTsImpl`,
  `Cslib.ForMathlib.ContextFreeGrammar.elimNilRulesImpl`,
  `Cslib.ForMathlib.ContextFreeGrammar.elimUnitRulesImpl`: early-stopping and hoisted compiler
  implementations of `nullableNTs`, `elimNilRules`, and `elimUnitRules`.
* `Cslib.ProperCNFNT`: index-tagged nonterminals for `properRulesToCNF`.
* `Cslib.properRulesToCNF`: effective conversion of proper rules into a `ChomskyNormalFormGrammar`
  with `nilRule = false`.

## Main results

* `Cslib.ForMathlib.ContextFreeGrammar.IsProper.nil_notMem_language`: a proper grammar does not
  generate `[]`.
* `Cslib.ChomskyNormalFormGrammar.isProper_toCFG_iff`: a CNF grammar is proper iff
  `nilRule = false`.
* `Cslib.ForMathlib.ContextFreeGrammar.isProper_toProper`,
  `Cslib.ForMathlib.ContextFreeGrammar.language_toProper`: `toProper` yields a proper grammar
  generating `g.language \ {[]}`.
* `Cslib.ForMathlib.ContextFreeGrammar.exists_proper_sdiff_nil`: every context-free grammar has a
  proper grammar generating its nonempty words.
* `Cslib.ForMathlib.ContextFreeGrammar.card_elimNilRules_le`,
  `Cslib.ForMathlib.ContextFreeGrammar.card_elimUnitRules_le`,
  `Cslib.length_properRulesToCNFRules_le`: bounds on the number of rules after each step, combined
  in `CslibFrontier.Computability.Languages.ChomskyNormalForm.Size`.
* `Cslib.ForMathlib.ContextFreeGrammar.exists_cnf_of_isProper`: every proper context-free grammar
  has an equivalent `ChomskyNormalFormGrammar` with `nilRule = false`.
* `Cslib.ForMathlib.ContextFreeGrammar.nullableNTs_eq_nullableNTsImpl`,
  `Cslib.ForMathlib.ContextFreeGrammar.elimNilRules_eq_elimNilRulesImpl`,
  `Cslib.ForMathlib.ContextFreeGrammar.elimUnitRules_eq_elimUnitRulesImpl`: unconditional
  `@[csimp]` compiler replacements for `nullableNTs`, `elimNilRules`, and `elimUnitRules`.

## References

* [J.-M. Autebert, J. Berstel and L. Boasson, *Context-Free Languages and Pushdown
  Automata*][AutebertBerstelBoasson1997]
-/

public section

namespace Cslib.ForMathlib.ContextFreeGrammar

open _root_.ContextFreeGrammar

variable {T : Type*}

/-- A context-free grammar is proper (in the sense of Autebert, Berstel and Boasson, Section 1.1)
when it has neither `ε`-rules (`A → ε`) nor unit rules (`A → B` with `B` a nonterminal). -/
@[expose] def IsProper (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, r.output ≠ [] ∧ ∀ B : g.NT, r.output ≠ [.nonterminal B]

/-- Every step in a grammar with no `ε`-rules is non-shrinking. -/
private theorem length_le_of_produces_ne_nil {g : ContextFreeGrammar T}
    (hne : ∀ r ∈ g.rules, r.output ≠ []) {u v : List (Symbol T g.NT)}
    (h : g.Produces u v) : u.length ≤ v.length := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  have hpos : 0 < r.output.length := List.length_pos_iff.mpr (hne r hr)
  simp only [List.length_append, List.length_singleton]
  omega

/-- Every derivation in a grammar with no `ε`-rules is non-shrinking. -/
private theorem length_le_of_derives_ne_nil {g : ContextFreeGrammar T}
    (hne : ∀ r ∈ g.rules, r.output ≠ []) {u v : List (Symbol T g.NT)}
    (h : g.Derives u v) : u.length ≤ v.length := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ hp ih => exact ih.trans (length_le_of_produces_ne_nil hne hp)

/-- Every derivation in a proper grammar is non-shrinking. -/
theorem IsProper.length_le_of_derives {g : ContextFreeGrammar T} (hg : IsProper g)
    {u v : List (Symbol T g.NT)} (h : g.Derives u v) : u.length ≤ v.length :=
  length_le_of_derives_ne_nil (fun r hr => (hg r hr).1) h

/-- No nonterminal of a proper grammar derives the empty word. -/
theorem IsProper.not_derives_nil {g : ContextFreeGrammar T} (hg : IsProper g) (A : g.NT) :
    ¬ g.Derives [.nonterminal A] [] := fun h => by
  have := hg.length_le_of_derives h
  simp at this

/-- A proper grammar does not generate the empty word. -/
theorem IsProper.nil_notMem_language {g : ContextFreeGrammar T} (hg : IsProper g) :
    [] ∉ g.language :=
  hg.not_derives_nil g.initial

section Properize

/-! ### Elimination of `ε`-rules -/

private def isNullableSym {N : Type*} [DecidableEq N] (S : Finset N) : Symbol T N → Bool
  | .terminal _ => false
  | .nonterminal B => decide (B ∈ S)

/-- One step of the nullable-nonterminal fixed-point computation. -/
private def nullableStep (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (S : Finset g.NT) : Finset g.NT :=
  S ∪ (g.rules.filter fun r => r.output.all (isNullableSym S)).image ContextFreeRule.input

/-- The nonterminals of `g` that derive `[]`, computed as a least fixed point over the finitely
many left-hand sides of rules (`mem_nullableNTs_iff`). -/
def nullableNTs (g : ContextFreeGrammar T) [DecidableEq g.NT] : Finset g.NT :=
  ((nullableStep g)^[(g.rules.image ContextFreeRule.input).card]) ∅

private theorem nullableStep_fixed (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    nullableStep g (nullableNTs g) = nullableNTs g :=
  Finset.iterate_fixed_of_subset
    (fun _ => Finset.subset_union_left)
    (fun _ hs => Finset.union_subset hs
      (Finset.image_subset_image (Finset.filter_subset _ _)))
    (Finset.empty_subset _)

/-- State returned by one Gauss-Seidel pass of the finite closure loop. -/
private structure ClosurePassState (α β : Type*) where
  /-- Remaining items whose target has not yet been added. -/
  rem : List α
  /-- Accumulated closed elements (without duplicates). -/
  seen : List β
  /-- Whether at least one new element was added during this pass. -/
  changed : Bool

/-- One tail-recursive Gauss-Seidel pass over `rem`, adding `target a` to `seen` when `ready seen a`
holds and dropping items whose target is already in `seen`. -/
@[specialize]
private def closurePass {α β : Type*} [BEq β]
    (target : α → β) (ready : List β → α → Bool)
    (rem nextRem : List α) (seen : List β) (changed : Bool) : ClosurePassState α β :=
  match rem with
  | [] => ⟨nextRem, seen, changed⟩
  | a :: rest =>
    if seen.contains (target a) then
      closurePass target ready rest nextRem seen changed
    else if ready seen a then
      closurePass target ready rest nextRem (target a :: seen) true
    else
      closurePass target ready rest (a :: nextRem) seen changed

/-- Early-stopping bounded fixed-point loop built on `closurePass`. -/
@[specialize]
private def closureLoop {α β : Type*} [BEq β]
    (target : α → β) (ready : List β → α → Bool) :
    ℕ → List α → List β → List β
  | 0, _, seen => seen
  | fuel + 1, rem, seen =>
    let st := closurePass target ready rem [] seen false
    if st.changed then closureLoop target ready fuel st.rem st.seen else st.seen

private theorem closurePass_spec {α β : Type*} [BEq β] [LawfulBEq β]
    {target : α → β} {ready : List β → α → Bool} {P : β → Prop} {U : α → Prop}
    (hstep : ∀ {S : List β}, (∀ x ∈ S, P x) → ∀ a, U a → ready S a = true → P (target a))
    {rem nextRem : List α} {seen : List β} {changed : Bool}
    (hrem : ∀ a ∈ rem, U a) (hnext : ∀ a ∈ nextRem, U a)
    (hnd : seen.Nodup) (hP : ∀ x ∈ seen, P x) :
    let st := closurePass target ready rem nextRem seen changed
    st.seen.Nodup ∧ (∀ x ∈ seen, x ∈ st.seen) ∧ (∀ x ∈ st.seen, P x) ∧
      (∀ a ∈ st.rem, U a) ∧ (∀ a ∈ nextRem, a ∈ st.rem) ∧
      (∀ a ∈ rem, a ∉ st.rem → target a ∈ st.seen) ∧
      (changed = true → st.changed = true) ∧
      (st.changed = false → st.seen = seen ∧ ∀ a ∈ rem, ready seen a = true → target a ∈ seen) ∧
      st.rem.length + (!changed && st.changed).toNat ≤ nextRem.length + rem.length := by
  induction rem generalizing nextRem seen changed with
  | nil =>
    cases changed <;> simp only [closurePass, Bool.not_false, Bool.not_true, Bool.and_false,
      Bool.false_and, Bool.toNat_false, Nat.add_zero, List.length_nil, le_refl] <;> grind
  | cons a rest ih =>
    simp only [closurePass]
    split_ifs with hmem hrdy
    · have := ih (changed := changed) (fun b hb => hrem b (List.mem_cons_of_mem _ hb)) hnext hnd hP
      have := List.contains_iff_mem.mp hmem
      grind
    · have := ih (changed := true) (fun b hb => hrem b (List.mem_cons_of_mem _ hb)) hnext
        (List.nodup_cons.mpr ⟨fun h => hmem (List.contains_iff_mem.mpr h), hnd⟩)
        fun x hx => (List.mem_cons.mp hx).elim
          (fun h => h ▸ hstep hP a (hrem a List.mem_cons_self) hrdy) (hP x)
      have := Bool.toNat_le
        (!changed && (closurePass target ready rest nextRem (target a :: seen) true).changed)
      grind
    · have := ih (changed := changed) (fun b hb => hrem b (List.mem_cons_of_mem _ hb))
        (fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ hrem a List.mem_cons_self) (hnext b))
        hnd hP
      grind

private theorem closureLoop_spec {α β : Type*} [BEq β] [LawfulBEq β]
    {target : α → β} {ready : List β → α → Bool} {P : β → Prop} {U : α → Prop}
    (hstep : ∀ {S : List β}, (∀ x ∈ S, P x) → ∀ a, U a → ready S a = true → P (target a))
    {fuel : ℕ} {rem : List α} {seen : List β}
    (hfuel : rem.length ≤ fuel) (hrem : ∀ a ∈ rem, U a)
    (hnd : seen.Nodup) (hP : ∀ x ∈ seen, P x)
    (hclosed : ∀ a, U a → a ∉ rem → target a ∈ seen) :
    let res := closureLoop target ready fuel rem seen
    res.Nodup ∧ (∀ x ∈ seen, x ∈ res) ∧ (∀ x ∈ res, P x) ∧
      (∀ a, U a → ready res a = true → target a ∈ res) := by
  induction fuel generalizing rem seen with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hfuel)
    exact ⟨hnd, fun _ h => h, hP, fun a ha _ => hclosed a ha List.not_mem_nil⟩
  | succ fuel ih =>
    obtain ⟨h1, h2, h3, h4, -, h6, -, h8, h9⟩ := closurePass_spec (changed := false) hstep hrem
      (fun _ h => absurd h List.not_mem_nil) hnd hP
    simp only [closureLoop]
    split_ifs with hch
    · obtain ⟨r1, r2, r3, r4⟩ := ih (by grind) h4 h1 h3 fun a ha hn =>
        Classical.byCases (fun hm => h6 a hm hn) fun hm => h2 _ (hclosed a ha hm)
      exact ⟨r1, fun x hx => r2 x (h2 x hx), r3, r4⟩
    · obtain ⟨hseq, hcl⟩ := h8 (Bool.eq_false_iff.mpr hch)
      exact ⟨h1, h2, h3, fun a ha hr => hseq.symm ▸ Classical.byCases
        (fun hm => hcl a hm (hseq ▸ hr)) fun hm => hclosed a ha hm⟩

/-- Nonterminal-only symbol test used to prefilter rules for `nullableNTsImpl`. -/
private def isNTSym {N : Type*} : Symbol T N → Bool
  | .terminal _ => false
  | .nonterminal _ => true

/-- Symbol nullability test against a list `S` of known nullable nonterminals. -/
private def isNullableSymList {N : Type*} [BEq N] (S : List N) : Symbol T N → Bool
  | .terminal _ => false
  | .nonterminal B => S.contains B

/-- Early-stopping list worker for `nullableNTsImpl`. -/
private def nullableNTsList {N : Type*} [DecidableEq N]
    (rules : List (ContextFreeRule T N)) : List N :=
  let cand := rules.filter fun r => r.output.all isNTSym
  closureLoop ContextFreeRule.input (fun S r => r.output.all (isNullableSymList S))
    cand.length cand []

private theorem nullableNTsList_spec (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (rules : List (ContextFreeRule T g.NT)) (hr : ∀ r, r ∈ rules ↔ r ∈ g.rules) :
    (nullableNTsList rules).Nodup ∧ ∀ A, A ∈ nullableNTsList rules ↔ A ∈ nullableNTs g := by
  let cand := rules.filter fun r => r.output.all isNTSym
  have hstep : ∀ {S : List g.NT}, (∀ x ∈ S, x ∈ nullableNTs g) →
      ∀ r, r ∈ cand → r.output.all (isNullableSymList S) = true → r.input ∈ nullableNTs g := by
    intro S hS r hrc hall
    rw [← nullableStep_fixed g, nullableStep, Finset.mem_union]
    refine Or.inr (Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨(hr r).mp (List.mem_of_mem_filter hrc), ?_⟩, rfl⟩)
    refine List.all_eq_true.mpr fun s hs => ?_
    have hsi := List.all_eq_true.mp hall s hs
    cases s with
    | terminal _ => exact absurd hsi Bool.false_ne_true
    | nonterminal B => exact decide_eq_true (hS B (List.contains_iff_mem.mp hsi))
  obtain ⟨hnd, -, hsound, hclosed⟩ := closureLoop_spec (U := (· ∈ cand)) hstep le_rfl
    (fun _ h => h) List.nodup_nil (fun _ h => absurd h List.not_mem_nil) (fun _ h h' => absurd h h')
  refine ⟨hnd, fun A => ⟨hsound A, fun hA => ?_⟩⟩
  have hiter : ∀ k B, B ∈ ((nullableStep g)^[k]) ∅ → B ∈ nullableNTsList rules := by
    intro k
    induction k with
    | zero => exact fun _ h => absurd h (Finset.notMem_empty _)
    | succ k ih =>
      intro B hB
      rw [Function.iterate_succ_apply', nullableStep, Finset.mem_union] at hB
      rcases hB with hB | hB
      · exact ih B hB
      · obtain ⟨r, hrf, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨hrmem, hall⟩ := Finset.mem_filter.mp hrf
        have hall' : ∀ s ∈ r.output,
            isNTSym s = true ∧ isNullableSymList (nullableNTsList rules) s = true := by
          intro s hs
          have hsi := List.all_eq_true.mp hall s hs
          cases s with
          | terminal _ => exact absurd hsi Bool.false_ne_true
          | nonterminal C => exact ⟨rfl, List.contains_iff_mem.mpr (ih C (of_decide_eq_true hsi))⟩
        exact hclosed r
          (List.mem_filter.mpr ⟨(hr r).mpr hrmem, List.all_eq_true.mpr fun s hs => (hall' s hs).1⟩)
          (List.all_eq_true.mpr fun s hs => (hall' s hs).2)
  exact hiter _ A hA

/-- Early-stopping compiler implementation of `nullableNTs` that prefilters terminal-containing
rules once and terminates as soon as a Gauss-Seidel pass discovers no new nullable nonterminal. -/
def nullableNTsImpl (g : ContextFreeGrammar T) [DecidableEq g.NT] : Finset g.NT :=
  Quot.lift
    (fun l =>
      ⟨Multiset.ofList (nullableNTsList l),
        letI := Classical.decEq T
        Multiset.coe_nodup.mpr
          (nullableNTsList_spec ⟨g.NT, g.initial, l.toFinset⟩ l
            (fun _ => List.mem_toFinset.symm)).1⟩)
    (fun l₁ l₂ hperm =>
      letI := Classical.decEq T
      have hfin : l₁.toFinset = l₂.toFinset :=
        Finset.ext fun _ => List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
      Finset.ext fun A =>
        Multiset.mem_coe.trans <|
        ((nullableNTsList_spec ⟨g.NT, g.initial, l₁.toFinset⟩ l₁
          (fun _ => List.mem_toFinset.symm)).2 A).trans <|
        (congrArg (fun s => A ∈ nullableNTs ⟨g.NT, g.initial, s⟩) hfin).to_iff.trans <|
        ((nullableNTsList_spec ⟨g.NT, g.initial, l₂.toFinset⟩ l₂
          (fun _ => List.mem_toFinset.symm)).2 A).symm.trans Multiset.mem_coe.symm)
    g.rules.val

/-- Proved compiler replacement of `nullableNTs` by `nullableNTsImpl`. -/
@[csimp] theorem nullableNTs_eq_nullableNTsImpl : @nullableNTs = @nullableNTsImpl := by
  funext T g _
  rcases g with ⟨NT, init, ⟨⟨l⟩, hnd⟩⟩
  ext A
  change A ∈ nullableNTs ⟨NT, init, ⟨Quot.mk _ l, hnd⟩⟩ ↔ A ∈ nullableNTsList l
  exact ((nullableNTsList_spec ⟨NT, init, ⟨Quot.mk _ l, hnd⟩⟩ l (fun _ => Iff.rfl)).2 A).symm

private theorem derives_nil_of_mem_nullableNTs {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {A : g.NT} (hA : A ∈ nullableNTs g) : g.Derives [.nonterminal A] [] := by
  have hstep : ∀ k A, A ∈ ((nullableStep g)^[k]) ∅ → g.Derives [.nonterminal A] [] := by
    intro k
    induction k with
    | zero => intro _ h; simp at h
    | succ k ih =>
      intro A hA
      rw [Function.iterate_succ_apply', nullableStep, Finset.mem_union] at hA
      rcases hA with hA | hA
      · exact ih A hA
      · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨hr_mem, hall⟩ := Finset.mem_filter.mp hr
        have hout : ∀ xs : List (Symbol T g.NT),
            xs.all (isNullableSym (((nullableStep g)^[k]) ∅)) = true → g.Derives xs [] := by
          intro xs
          induction xs with
          | nil => intro _; exact .refl _
          | cons s rest ih_r =>
            intro hxs
            simp only [List.all_cons, Bool.and_eq_true] at hxs
            cases s with
            | terminal _ => simp [isNullableSym] at hxs
            | nonterminal B =>
              have hB : g.Derives [.nonterminal B] [] := ih B (of_decide_eq_true hxs.1)
              simpa only [List.nil_append, List.singleton_append] using
                Derives.append (u := [.nonterminal B]) (v := rest) hB (ih_r hxs.2)
        exact (produces_nonterminal_iff.mpr ⟨r, hr_mem, rfl, rfl⟩).trans_derives
          (hout r.output hall)
  exact hstep _ A hA

/-- `DropNullable S u v` holds when `v` is obtained from `u` by optionally erasing nonterminals in
`S`. -/
private inductive DropNullable {N : Type*} (S : Finset N) :
    List (Symbol T N) → List (Symbol T N) → Prop
  | nil : DropNullable S [] []
  | keep (s : Symbol T N) {u v} : DropNullable S u v → DropNullable S (s :: u) (s :: v)
  | drop {B : N} {u v} : B ∈ S → DropNullable S u v → DropNullable S (.nonterminal B :: u) v

private theorem DropNullable.refl {N : Type*} {S : Finset N} (u : List (Symbol T N)) :
    DropNullable S u u := by
  induction u with
  | nil => exact .nil
  | cons s u ih => exact .keep s ih

private theorem DropNullable.append {N : Type*} {S : Finset N} {u₁ u₂ v₁ v₂ : List (Symbol T N)}
    (h₁ : DropNullable S u₁ v₁) (h₂ : DropNullable S u₂ v₂) :
    DropNullable S (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h₁ with
  | nil => simpa only [List.nil_append] using h₂
  | keep s _ ih => exact .keep s ih
  | drop hB _ ih => exact .drop hB ih

private theorem DropNullable.append_split {N : Type*} {S : Finset N}
    {u₁ u₂ v : List (Symbol T N)} (h : DropNullable S (u₁ ++ u₂) v) :
    ∃ v₁ v₂, v = v₁ ++ v₂ ∧ DropNullable S u₁ v₁ ∧ DropNullable S u₂ v₂ := by
  induction u₁ generalizing v with
  | nil => exact ⟨[], v, rfl, .nil, h⟩
  | cons s u₁ ih =>
    cases h with
    | keep _ h' =>
      obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := ih h'
      exact ⟨s :: v₁, v₂, rfl, .keep s h₁, h₂⟩
    | drop hB h' =>
      obtain ⟨v₁, v₂, rfl, h₁, h₂⟩ := ih h'
      exact ⟨v₁, v₂, rfl, .drop hB h₁, h₂⟩

private theorem DropNullable.all_nullable_of_nil {N : Type*} [DecidableEq N] {S : Finset N}
    {u : List (Symbol T N)} (h : DropNullable S u []) :
    u.all (isNullableSym S) = true := by
  induction u with
  | nil => rfl
  | cons s rest ih =>
    cases h with
    | drop hB h' =>
      simp only [List.all_cons, isNullableSym, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hB, ih h'⟩

private theorem derives_of_dropNullable {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {u v : List (Symbol T g.NT)} (h : DropNullable (nullableNTs g) u v) : g.Derives u v := by
  induction h with
  | nil => exact .refl _
  | keep s _ ih => exact ih.append_left [s]
  | drop hB _ ih =>
    simpa only [List.nil_append, List.singleton_append] using
      Derives.append (u := [.nonterminal _]) (derives_nil_of_mem_nullableNTs hB) ih

/-- Enumerate all lists obtained from `u` by optionally dropping nonterminals in `S`. -/
private def dropNullableList {N : Type*} [DecidableEq N] (S : Finset N) :
    List (Symbol T N) → List (List (Symbol T N))
  | [] => [[]]
  | s :: rest =>
    let tails := dropNullableList S rest
    match s with
    | .nonterminal B =>
      if B ∈ S then tails.map (s :: ·) ++ tails else tails.map (s :: ·)
    | .terminal _ => tails.map (s :: ·)

private theorem mem_dropNullableList {N : Type*} [DecidableEq N] {S : Finset N}
    {u v : List (Symbol T N)} :
    v ∈ dropNullableList S u ↔ DropNullable S u v := by
  induction u generalizing v with
  | nil =>
    simp only [dropNullableList, List.mem_singleton]
    exact ⟨fun h => by subst h; exact .nil, fun h => by cases h; rfl⟩
  | cons s rest ih =>
    cases s with
    | terminal a =>
      simp only [dropNullableList, List.mem_map]
      constructor
      · rintro ⟨v', hv', rfl⟩
        exact .keep _ (ih.mp hv')
      · intro h
        cases h with
        | keep _ h' => exact ⟨_, ih.mpr h', rfl⟩
    | nonterminal B =>
      simp only [dropNullableList]
      split_ifs with hB
      · simp only [List.mem_append, List.mem_map]
        constructor
        · rintro (⟨v', hv', rfl⟩ | hv)
          · exact .keep _ (ih.mp hv')
          · exact .drop hB (ih.mp hv)
        · intro h
          cases h with
          | keep _ h' => exact Or.inl ⟨_, ih.mpr h', rfl⟩
          | drop _ h' => exact Or.inr (ih.mpr h')
      · simp only [List.mem_map]
        constructor
        · rintro ⟨v', hv', rfl⟩
          exact .keep _ (ih.mp hv')
        · intro h
          cases h with
          | keep _ h' => exact ⟨_, ih.mpr h', rfl⟩
          | drop hmem _ => exact absurd hmem hB

/-- The finite set of rules of `g.elimNil`, obtained by dropping nullable nonterminals from every
right-hand side and discarding empty outputs. -/
@[nospecialize, noinline] def elimNilRules [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : Finset (ContextFreeRule T g.NT) :=
  g.rules.biUnion fun r =>
    ((dropNullableList (nullableNTs g) r.output).filter (· ≠ [])).toFinset.image
      fun v => ⟨r.input, v⟩

private theorem mem_elimNilRules [DecidableEq T] {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {r : ContextFreeRule T g.NT} :
    r ∈ elimNilRules g ↔
      r.output ≠ [] ∧ ∃ r' ∈ g.rules, r'.input = r.input ∧
        DropNullable (nullableNTs g) r'.output r.output := by
  simp only [elimNilRules, Finset.mem_biUnion, Finset.mem_image, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, mem_dropNullableList]
  constructor
  · rintro ⟨r', hr', v, ⟨hd, hne⟩, rfl⟩
    exact ⟨hne, r', hr', rfl, hd⟩
  · rintro ⟨hne, r', hr', hin, hd⟩
    exact ⟨r', hr', r.output, ⟨hd, hne⟩, by cases r; simpa using hin⟩

private theorem dropNullable_iff_eq_of_any_false {N : Type*} [DecidableEq N] {S : Finset N}
    {u v : List (Symbol T N)} (h : u.any (isNullableSym S) = false) :
    DropNullable S u v ↔ v = u := by
  induction u generalizing v with
  | nil =>
    constructor
    · intro hd
      cases hd
      rfl
    · rintro rfl
      exact .nil
  | cons s rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    refine ⟨fun hd => ?_, fun hv => hv ▸ .keep s ((ih h.2).mpr rfl)⟩
    cases hd with
    | keep _ h' => exact congrArg (s :: ·) ((ih h.2).mp h')
    | drop hB _ =>
      have h1 := h.1
      rw [isNullableSym, decide_eq_true hB] at h1
      exact absurd h1 Bool.false_ne_true.symm

/-- Nonempty-nullable worker for `elimNilRulesImpl`, parameterized by `nulls` so `nullableNTs g`
is evaluated once and never floated into per-rule filters. -/
@[noinline]
private def elimNilWith [DecidableEq T] {N : Type*} [DecidableEq N]
    (nulls : Finset N) (rules : Finset (ContextFreeRule T N)) : Finset (ContextFreeRule T N) :=
  let untouched := rules.filter fun r => !r.output.isEmpty && !r.output.any (isNullableSym nulls)
  let touched := rules.filter fun r => r.output.any (isNullableSym nulls)
  let extra := touched.biUnion fun r =>
    ((dropNullableList nulls r.output).filter (· ≠ [])).toFinset.image fun v => ⟨r.input, v⟩
  extra ∪ untouched

/-- Hoisted compiler implementation of `elimNilRules` that computes `nullableNTs g` once, uses a
linear filter when no nonterminal is nullable, and splits rules touching nullable nonterminals from
untouched rules otherwise. -/
def elimNilRulesImpl [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : Finset (ContextFreeRule T g.NT) :=
  let N := nullableNTs g
  if ∅ = N then
    g.rules.filter fun r => !r.output.isEmpty
  else
    elimNilWith N g.rules

/-- Proved compiler replacement of `elimNilRules` by `elimNilRulesImpl`. -/
@[csimp] theorem elimNilRules_eq_elimNilRulesImpl : @elimNilRules = @elimNilRulesImpl := by
  funext T _ g _
  ext ⟨rA, rv⟩
  rw [mem_elimNilRules, elimNilRulesImpl]
  dsimp only
  split_ifs with hN
  · have hany : ∀ u : List (Symbol T g.NT), u.any (isNullableSym (nullableNTs g)) = false := by
      intro u
      rw [← hN]
      refine List.any_eq_false.mpr fun s _ => ?_
      cases s with
      | terminal _ => exact Bool.false_ne_true
      | nonterminal B => exact fun h => Finset.notMem_empty B (of_decide_eq_true h)
    simp only [Finset.mem_filter, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    constructor
    · rintro ⟨hne, ⟨rA', rv'⟩, hr', rfl, hd⟩
      obtain rfl := (dropNullable_iff_eq_of_any_false (hany rv')).mp hd
      exact ⟨hr', hne⟩
    · rintro ⟨hr, hne⟩
      exact ⟨hne, ⟨rA, rv⟩, hr, rfl, .refl _⟩
  · simp only [elimNilWith, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      mem_dropNullableList, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    constructor
    · rintro ⟨hne, ⟨rA', rv'⟩, hr', rfl, hd⟩
      cases hany : rv'.any (isNullableSym (nullableNTs g))
      · obtain rfl := (dropNullable_iff_eq_of_any_false hany).mp hd
        exact Or.inr ⟨hr', hne, hany⟩
      · exact Or.inl ⟨⟨rA', rv'⟩, ⟨hr', hany⟩, rv, ⟨hd, hne⟩, rfl⟩
    · rintro (⟨r', ⟨hr', _⟩, v, ⟨hd, hne⟩, hmk⟩ | ⟨hr, hne, _⟩)
      · obtain ⟨rfl, rfl⟩ := ContextFreeRule.mk.inj hmk
        exact ⟨hne, r', hr', rfl, hd⟩
      · exact ⟨hne, ⟨rA, rv⟩, hr, rfl, .refl _⟩

private theorem length_dropNullableList_le {N : Type*} [DecidableEq N] (S : Finset N)
    (u : List (Symbol T N)) : (dropNullableList S u).length ≤ 2 ^ u.length := by
  induction u with
  | nil => simp [dropNullableList]
  | cons s rest ih =>
    rw [List.length_cons, pow_succ]
    cases s with
    | terminal a => grind [dropNullableList]
    | nonterminal B => grind [dropNullableList]

/-- Eliminating `ε`-rules replaces a rule by at most one rule for each set of positions of its
right-hand side. The number of rules can therefore grow exponentially in the length of the
right-hand sides, but only linearly in the number of rules. -/
theorem card_elimNilRules_le [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (elimNilRules g).card ≤ ∑ r ∈ g.rules, 2 ^ r.output.length :=
  Finset.card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ =>
    Finset.card_image_le.trans <| (List.toFinset_card_le _).trans <|
      List.length_filter_le _ _ |>.trans <| length_dropNullableList_le _ _

/-- Every rule of `elimNil g` comes from a rule of `g` with the same left-hand side by erasing
symbols from the right-hand side. -/
theorem exists_sublist_of_mem_elimNilRules [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] {r : ContextFreeRule T g.NT} (hr : r ∈ elimNilRules g) :
    ∃ r' ∈ g.rules, r'.input = r.input ∧ r.output.Sublist r'.output := by
  obtain ⟨-, r', hr', hin, hd⟩ := mem_elimNilRules.mp hr
  refine ⟨r', hr', hin, ?_⟩
  generalize r'.output = u at hd
  generalize r.output = v at hd
  clear hin hr' hr
  induction hd with
  | nil => exact .slnil
  | keep _ _ ih => exact ih.cons_cons _
  | drop _ _ ih => exact ih.cons _

private theorem derives_of_elimNilRules [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] {u v : List (Symbol T g.NT)}
    (h : (⟨g.NT, g.initial, elimNilRules g⟩ : ContextFreeGrammar T).Derives u v) :
    g.Derives u v := by
  induction h with
  | refl => exact .refl _
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨_, r', hr', hin, hdrop⟩ := mem_elimNilRules.mp hr
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hstep : g.Derives [.nonterminal r.input] r.output :=
      (produces_nonterminal_iff.mpr ⟨r', hr', hin, rfl⟩).trans_derives
        (derives_of_dropNullable hdrop)
    exact ih.trans (by
      simpa only [List.append_assoc] using
        Derives.append_left (Derives.append_right hstep q) p)

private theorem exists_elimNilRules_derives [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] {u : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives u (w.map .terminal)) :
    ∃ v, DropNullable (nullableNTs g) u v ∧
      (⟨g.NT, g.initial, elimNilRules g⟩ : ContextFreeGrammar T).Derives v (w.map .terminal) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨w.map .terminal, .refl _, .refl _⟩
  | head hp _ ih =>
    obtain ⟨v', hv', hder⟩ := ih
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨vpq, vq, rfl, hvpq, hvq⟩ := hv'.append_split
    obtain ⟨vp, vr, rfl, hvp, hvr⟩ := hvpq.append_split
    by_cases hvr_nil : vr = []
    · subst hvr_nil
      have hA : r.input ∈ nullableNTs g := by
        rw [← nullableStep_fixed g, nullableStep, Finset.mem_union]
        exact Or.inr (Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨hr, hvr.all_nullable_of_nil⟩, rfl⟩)
      refine ⟨vp ++ vq, ?_, by simpa only [List.append_nil] using hder⟩
      have hmid : DropNullable (nullableNTs g) ([.nonterminal r.input] ++ q) vq := by
        simpa only [List.singleton_append] using DropNullable.drop hA hvq
      simpa only [List.append_assoc] using hvp.append hmid
    · have hrule : ⟨r.input, vr⟩ ∈ elimNilRules g :=
        mem_elimNilRules.mpr ⟨hvr_nil, r, hr, rfl, hvr⟩
      have hmid : DropNullable (nullableNTs g) ([.nonterminal r.input] ++ q)
          ([.nonterminal r.input] ++ vq) := by
        simpa only [List.singleton_append] using DropNullable.keep (.nonterminal r.input) hvq
      refine ⟨vp ++ [.nonterminal r.input] ++ vq, by
        simpa only [List.append_assoc] using hvp.append hmid, ?_⟩
      exact Produces.trans_derives
        ⟨⟨r.input, vr⟩, hrule, ContextFreeRule.rewrites_of_exists_parts _ vp vq⟩ hder

/-- Effective elimination of `ε`-rules from `g`, preserving all nonempty derived words. -/
abbrev elimNil [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := elimNilRules g

/-- Every rule of `elimNil g` has nonempty right-hand side. -/
theorem elimNil_output_ne_nil [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {r : ContextFreeRule T (elimNil g).NT} (hr : r ∈ (elimNil g).rules) : r.output ≠ [] :=
  (mem_elimNilRules.mp hr).1

/-- `elimNil g` generates exactly the nonempty words of `g.language`. -/
theorem language_elimNil [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (elimNil g).language = g.language \ {[]} := by
  ext w
  change (⟨g.NT, g.initial, elimNilRules g⟩ : ContextFreeGrammar T).Derives
      [.nonterminal g.initial] (w.map .terminal) ↔ w ∈ g.language ∧ w ≠ []
  constructor
  · intro hw
    refine ⟨derives_of_elimNilRules hw, ?_⟩
    rintro rfl
    have hlen := length_le_of_derives_ne_nil
      (g := (⟨g.NT, g.initial, elimNilRules g⟩ : ContextFreeGrammar T))
      (fun _ hr => (mem_elimNilRules.mp hr).1) hw
    simp at hlen
  · rintro ⟨hw, hne⟩
    obtain ⟨v, hv, hder⟩ := exists_elimNilRules_derives hw
    cases hv with
    | keep _ hnil => cases hnil; exact hder
    | drop _ hnil =>
      cases hnil
      have heq := (derives_map_terminal_iff
        (g := (⟨g.NT, g.initial, elimNilRules g⟩ : ContextFreeGrammar T)) (w := [])).mp hder
      exact absurd (List.map_eq_nil_iff.mp heq) hne

/-- A nonterminal belongs to `nullableNTs g` exactly when it derives the empty word. -/
theorem mem_nullableNTs_iff {g : ContextFreeGrammar T} [DecidableEq g.NT] {A : g.NT} :
    A ∈ nullableNTs g ↔ g.Derives [.nonterminal A] [] := by
  classical
  refine ⟨derives_nil_of_mem_nullableNTs, fun h => ?_⟩
  obtain ⟨v, hv, hder⟩ := exists_elimNilRules_derives (w := []) h
  have hlen := length_le_of_derives_ne_nil (g := elimNil g) (fun _ hr => elimNil_output_ne_nil g hr)
    hder
  rw [List.map_nil, List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at hlen
  subst hlen
  cases hv with
  | drop hA _ => exact hA

/-- The empty word belongs to `g.language` exactly when the start symbol is nullable. -/
theorem nil_mem_language_iff {g : ContextFreeGrammar T} [DecidableEq g.NT] :
    [] ∈ g.language ↔ g.initial ∈ nullableNTs g :=
  mem_nullableNTs_iff.symm

/-! ### Elimination of unit rules -/

/-- One step of the finite unit-reachability computation from a set of nonterminals. -/
private def unitReachStep (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (S : Finset g.NT) : Finset g.NT :=
  S ∪ (g.rules.filter fun r => r.input ∈ S).biUnion fun r =>
    match r.output with
    | [.nonterminal B] => {B}
    | _ => ∅

/-- All nonterminals appearing as the target of a unit rule in `g`. -/
private def unitTargets (g : ContextFreeGrammar T) [DecidableEq g.NT] : Finset g.NT :=
  g.rules.biUnion fun r =>
    match r.output with
    | [.nonterminal B] => {B}
    | _ => ∅

/-- The finite set of nonterminals reachable from `A` by zero or more unit rules in `g`. -/
private def unitReach (g : ContextFreeGrammar T) [DecidableEq g.NT] (A : g.NT) : Finset g.NT :=
  ((unitReachStep g)^[(insert A (unitTargets g)).card]) {A}

private theorem unitReachStep_fixed (g : ContextFreeGrammar T) [DecidableEq g.NT] (A : g.NT) :
    unitReachStep g (unitReach g A) = unitReach g A :=
  Finset.iterate_fixed_of_subset
    (fun _ => Finset.subset_union_left)
    (fun _ hs => Finset.union_subset hs <|
      (Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset _ _)).trans
        (Finset.subset_insert A _))
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self A _))

private theorem mem_unitReach_iff {g : ContextFreeGrammar T} [DecidableEq g.NT] {A B : g.NT} :
    B ∈ unitReach g A ↔ Relation.ReflTransGen (UnitStep g) A B := by
  constructor
  · intro hB
    have hstep : ∀ k B, B ∈ ((unitReachStep g)^[k]) {A} →
        Relation.ReflTransGen (UnitStep g) A B := by
      intro k
      induction k with
      | zero =>
        intro B hB
        rw [Function.iterate_zero_apply, Finset.mem_singleton] at hB
        exact hB ▸ .refl
      | succ k ih =>
        intro B hB
        rw [Function.iterate_succ_apply', unitReachStep, Finset.mem_union] at hB
        rcases hB with hB | hB
        · exact ih B hB
        · obtain ⟨⟨inp, out⟩, hr, hBr⟩ := Finset.mem_biUnion.mp hB
          obtain ⟨hr_mem, hC⟩ := Finset.mem_filter.mp hr
          match out with
          | [.nonterminal D] =>
            obtain rfl := Finset.mem_singleton.mp hBr
            exact (ih inp hC).tail hr_mem
          | [] | [.terminal _] | _ :: _ :: _ => simp at hBr
    exact hstep _ B hB
  · intro h
    induction h with
    | refl =>
      exact Function.id_le_iterate_of_id_le (f := unitReachStep g)
        (fun _ => Finset.subset_union_left) _ {A} (Finset.mem_singleton_self A)
    | tail _ hstep ih =>
      rw [← unitReachStep_fixed g A, unitReachStep, Finset.mem_union]
      refine Or.inr (Finset.mem_biUnion.mpr
        ⟨⟨_, [.nonterminal _]⟩, Finset.mem_filter.mpr ⟨hstep, ih⟩, Finset.mem_singleton_self _⟩)

private def isNonUnitOutput {N : Type*} : List (Symbol T N) → Bool
  | [.nonterminal _] => false
  | _ => true

private theorem isNonUnitOutput_eq_true_iff {N : Type*} (l : List (Symbol T N)) :
    isNonUnitOutput l = true ↔ ∀ C, l ≠ [.nonterminal C] := by
  match l with
  | [] => simp [isNonUnitOutput]
  | [.terminal _] => simp [isNonUnitOutput]
  | [.nonterminal _] => simp [isNonUnitOutput]
  | _ :: _ :: _ => simp [isNonUnitOutput]

/-- The finite set of rules of `g.elimUnit`, obtained by composing unit-rule chains with non-unit
productions. -/
@[nospecialize, noinline] def elimUnitRules [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : Finset (ContextFreeRule T g.NT) :=
  (g.rules.image ContextFreeRule.input).biUnion fun A =>
    (unitReach g A).biUnion fun B =>
      (g.rules.filter fun r => r.input = B ∧ isNonUnitOutput r.output = true).image
        fun r => ⟨A, r.output⟩

private theorem mem_elimUnitRules [DecidableEq T] {g : ContextFreeGrammar T} [DecidableEq g.NT]
    {r : ContextFreeRule T g.NT} :
    r ∈ elimUnitRules g ↔
      (∀ C, r.output ≠ [.nonterminal C]) ∧
      ∃ B, Relation.ReflTransGen (UnitStep g) r.input B ∧ ⟨B, r.output⟩ ∈ g.rules := by
  simp only [elimUnitRules, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    mem_unitReach_iff, isNonUnitOutput_eq_true_iff]
  constructor
  · rintro ⟨A, -, B, hAB, r', ⟨hr', rfl, hnu⟩, rfl⟩
    exact ⟨hnu, r'.input, hAB, by cases r'; exact hr'⟩
  · rintro ⟨hnu, B, hAB, hBr⟩
    have hA : ∃ r₀ ∈ g.rules, r₀.input = r.input := by
      cases hAB using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨⟨r.input, r.output⟩, hBr, rfl⟩
      | head hstep _ _ => exact ⟨_, hstep, rfl⟩
    exact ⟨r.input, hA, B, hAB, ⟨B, r.output⟩, ⟨hBr, rfl, hnu⟩, rfl⟩

/-- Disjoint-LHS union of per-source unit-expanded rules over `unitSources`, running early-stopping
unit reachability over `unitPairs` and prefiltering `nonUnit` to unit-endpoint left-hand sides. -/
private def buildUnitExtra [DecidableEq T] {N : Type*} [DecidableEq N]
    (unitSources : Finset N) (unitPairs : List (N × N))
    (nonUnit : List (ContextFreeRule T N)) : Finset (ContextFreeRule T N) :=
  let relNonUnit := nonUnit.filter fun r =>
    decide (r.input ∈ unitSources) || unitPairs.any fun p => decide (r.input = p.2)
  unitSources.disjiUnion
    (fun A =>
      let reach := closureLoop Prod.snd (fun S p => S.contains p.1) unitPairs.length unitPairs [A]
      ((relNonUnit.filter fun r => reach.contains r.input).map fun r =>
        (⟨A, r.output⟩ : ContextFreeRule T N)).toFinset)
    (fun _ _ _ _ hne =>
      Finset.disjoint_left.mpr fun _ h₁ h₂ =>
        (List.mem_map.mp (List.mem_toFinset.mp h₁)).elim fun _ ⟨_, heq₁⟩ =>
          (List.mem_map.mp (List.mem_toFinset.mp h₂)).elim fun _ ⟨_, heq₂⟩ =>
            hne (congrArg ContextFreeRule.input (heq₁.trans heq₂.symm)))

private theorem mem_buildUnitExtra [DecidableEq T] {N : Type*} [DecidableEq N]
    {unitSources : Finset N} {unitPairs : List (N × N)}
    {nonUnit : List (ContextFreeRule T N)} {r : ContextFreeRule T N} :
    r ∈ buildUnitExtra unitSources unitPairs nonUnit ↔
      r.input ∈ unitSources ∧
      ∃ B, Relation.ReflTransGen (fun x y => (x, y) ∈ unitPairs) r.input B ∧
        ⟨B, r.output⟩ ∈ nonUnit := by
  unfold buildUnitExtra
  refine Finset.mem_disjiUnion.trans ?_
  have hreach (A) : ∀ B,
      B ∈ closureLoop Prod.snd (fun S p => S.contains p.1) unitPairs.length unitPairs [A] ↔
        Relation.ReflTransGen (fun x y => (x, y) ∈ unitPairs) A B := by
    obtain ⟨-, hA, hsound, hclosed⟩ := closureLoop_spec (U := (· ∈ unitPairs))
      (P := Relation.ReflTransGen (fun x y => (x, y) ∈ unitPairs) A)
      (fun hS _ hp hm => (hS _ (List.contains_iff_mem.mp hm)).tail hp) le_rfl (fun _ h => h)
      (List.nodup_singleton A) (fun _ hx => List.mem_singleton.mp hx ▸ .refl) fun _ h => absurd h
    exact fun B => ⟨hsound B, fun h => h.rec (hA A (List.mem_singleton_self A))
      fun _ hp ih => hclosed _ hp (List.contains_iff_mem.mpr ih)⟩
  rcases r with ⟨rA, rv⟩
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.contains_iff_mem,
    Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, hreach]
  refine ⟨fun ⟨_, hA, _, ⟨⟨hBnu, _⟩, hAB⟩, hmk⟩ => ?_, fun ⟨hA, B, hAB, hBnu⟩ =>
    ⟨rA, hA, ⟨B, rv⟩, ⟨⟨hBnu, hAB.rec (Or.inl hA) fun _ hp _ => Or.inr ⟨_, hp, rfl⟩⟩, hAB⟩, rfl⟩⟩
  obtain ⟨rfl, rfl⟩ := ContextFreeRule.mk.inj hmk
  exact ⟨hA, _, hAB, hBnu⟩

/-- Extract `(A, B)` pairs from unit rules `A → B` via core `List.filterMap`. -/
private def unitPairsOf {N : Type*} (rs : List (ContextFreeRule T N)) : List (N × N) :=
  rs.filterMap fun r => match r.output with | [.nonterminal B] => some (r.input, B) | _ => none

private theorem mem_unitPairsOf {N : Type*} {rs : List (ContextFreeRule T N)} {a b : N} :
    (a, b) ∈ unitPairsOf rs ↔ ⟨a, [.nonterminal b]⟩ ∈ rs := by
  simp only [unitPairsOf, List.mem_filterMap]
  refine ⟨fun ⟨⟨_, out⟩, hr, h⟩ => ?_, fun hr => ⟨⟨a, [.nonterminal b]⟩, hr, rfl⟩⟩
  match out, h with
  | [.nonterminal _], rfl => exact hr

/-- Nonempty-unit worker for `elimUnitRulesImpl`, parameterized by `unitSources` so
`unitRules.image ContextFreeRule.input` is evaluated once and never floated into filters. -/
@[noinline]
private def elimUnitWith [DecidableEq T] {N : Type*} [DecidableEq N]
    (unitRules : Finset (ContextFreeRule T N)) (unitSources : Finset N)
    (nonUnit : Finset (ContextFreeRule T N)) : Finset (ContextFreeRule T N) :=
  let untouched := nonUnit.filter fun r => !decide (r.input ∈ unitSources)
  let liftExtra (u n : Multiset (ContextFreeRule T N)) : Finset (ContextFreeRule T N) :=
    Quotient.lift
      (fun ul =>
        Quotient.lift
          (fun nl => buildUnitExtra unitSources (unitPairsOf ul) nl)
          (fun _ _ hperm => Finset.ext fun _ =>
            mem_buildUnitExtra.trans <|
              (and_congr_right fun _ => exists_congr fun _ =>
                and_congr_right fun _ => List.Perm.mem_iff hperm).trans mem_buildUnitExtra.symm)
          n)
      (fun ul₁ ul₂ hperm =>
        Quotient.inductionOn n fun _ =>
          have hp : (fun x y => (x, y) ∈ unitPairsOf ul₁) =
              (fun x y => (x, y) ∈ unitPairsOf ul₂) :=
            funext fun _ => funext fun _ =>
              propext (mem_unitPairsOf.trans ((List.Perm.mem_iff hperm).trans mem_unitPairsOf.symm))
          Finset.ext fun _ =>
            mem_buildUnitExtra.trans <|
              (and_congr_right fun _ => exists_congr fun _ =>
                and_congr_left fun _ =>
                  (congrArg (fun rel => Relation.ReflTransGen rel _ _) hp).to_iff).trans
                mem_buildUnitExtra.symm)
      u
  Finset.disjUnion (liftExtra unitRules.val nonUnit.val) untouched <|
    Finset.disjoint_left.mpr fun r hre hru =>
      have hnot : r.input ∉ unitSources :=
        decide_eq_false_iff_not.mp ((Bool.not_eq_true' _).mp (Finset.mem_filter.mp hru).2)
      hnot (Quotient.inductionOn₂ (motive := fun u n => r ∈ liftExtra u n → r.input ∈ unitSources)
        unitRules.val nonUnit.val (fun _ _ h => (mem_buildUnitExtra.mp h).1) hre)

/-- Fast compiler implementation of `elimUnitRules` that returns `g.rules` immediately when there
are no unit rules, pre-splits unit and non-unit rules once, runs early-stopping unit reachability
only from unit-rule sources over unit pairs, and combines per-source rules via disjoint union. -/
def elimUnitRulesImpl [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] : Finset (ContextFreeRule T g.NT) :=
  let unitRules := g.rules.filter fun r => !isNonUnitOutput r.output
  if ∅ = unitRules then
    g.rules
  else
    let unitSources := unitRules.image ContextFreeRule.input
    let nonUnit := g.rules.filter fun r => isNonUnitOutput r.output
    elimUnitWith unitRules unitSources nonUnit

/-- Proved compiler replacement of `elimUnitRules` by `elimUnitRulesImpl`. -/
@[csimp] theorem elimUnitRules_eq_elimUnitRulesImpl : @elimUnitRules = @elimUnitRulesImpl := by
  funext T _ g _
  ext ⟨rA, rv⟩
  simp only [mem_elimUnitRules, elimUnitRulesImpl]
  split_ifs with hempty
  · have hno : ∀ A B, ¬ UnitStep g A B := fun A B h => Finset.notMem_empty _
      (hempty.symm ▸
        (Finset.mem_filter (p := fun r : ContextFreeRule T g.NT => !isNonUnitOutput r.output)).mpr
          ⟨h, rfl⟩)
    exact ⟨fun ⟨_, _, h, hr⟩ => h.head_induction_on hr fun hs _ _ => absurd hs (hno _ _),
      fun hr => ⟨fun C hC => hno rA C (Eq.subst (motive := fun l => ⟨rA, l⟩ ∈ g.rules) hC hr),
        rA, .refl, hr⟩⟩
  · rw [elimUnitWith, Finset.mem_disjUnion]
    set unitRules := g.rules.filter fun r => !isNonUnitOutput r.output
    set nonUnit := g.rules.filter fun r => isNonUnitOutput r.output
    obtain ⟨ul, hul⟩ := Quotient.exists_rep unitRules.val
    obtain ⟨nl, hnl⟩ := Quotient.exists_rep nonUnit.val
    simp only [← hul, ← hnl, Quotient.lift_mk]
    have hnl_iff : ∀ q, q ∈ nl ↔ q ∈ nonUnit := fun q =>
      Multiset.mem_coe.symm.trans (congrArg (fun m : Multiset _ => q ∈ m) hnl).to_iff
    have hpairs : ∀ x y, (x, y) ∈ unitPairsOf ul ↔ UnitStep g x y := fun x y =>
      mem_unitPairsOf.trans <| Multiset.mem_coe.symm.trans <|
        (congrArg (fun m : Multiset _ => ⟨x, [.nonterminal y]⟩ ∈ m) hul).to_iff.trans <|
          (Finset.mem_filter (s := g.rules)).trans ⟨And.left, fun hs => ⟨hs, rfl⟩⟩
    simp only [mem_buildUnitExtra, hpairs, hnl_iff, nonUnit, Finset.mem_filter,
      isNonUnitOutput_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨fun ⟨hnu, B, hAB, hBr⟩ => ?_, fun h => h.elim
      (fun ⟨_, B, hAB, hBr, hnu⟩ => ⟨hnu, B, hAB, hBr⟩) fun ⟨⟨hr, hnu⟩, _⟩ => ⟨hnu, rA, .refl, hr⟩⟩
    exact hAB.cases_head.elim
      (fun h => Classical.byCases (fun hA => Or.inl ⟨hA, rA, .refl, h.symm ▸ hBr, hnu⟩)
        fun hA => Or.inr ⟨⟨h.symm ▸ hBr, hnu⟩, hA⟩)
      fun ⟨C, hstep, hrest⟩ => Or.inl ⟨Finset.mem_image.mpr
        ⟨⟨rA, [.nonterminal C]⟩, Finset.mem_filter.mpr ⟨hstep, rfl⟩, rfl⟩,
        B, .head hstep hrest, hBr, hnu⟩

/-- Every rule of `elimUnit g` combines the left-hand side of a rule of `g` with the right-hand side
of a rule of `g`. -/
theorem exists_rules_of_mem_elimUnitRules [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] {r : ContextFreeRule T g.NT} (hr : r ∈ elimUnitRules g) :
    (∃ r₁ ∈ g.rules, r₁.input = r.input) ∧ ∃ r₂ ∈ g.rules, r₂.output = r.output := by
  obtain ⟨A, hA, hr⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨B, -, hr⟩ := Finset.mem_biUnion.mp hr
  obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨Finset.mem_image.mp hA, r₂, Finset.mem_of_mem_filter r₂ hr₂, rfl⟩

/-- Eliminating unit rules gives at most one rule for each left-hand side and each rule. -/
theorem card_elimUnitRules_le [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (elimUnitRules g).card ≤ (g.rules.image ContextFreeRule.input).card * g.rules.card := by
  rw [← Finset.card_product]
  refine (Finset.card_le_card (t := (g.rules.image ContextFreeRule.input ×ˢ g.rules).image
    fun p => ⟨p.1, p.2.output⟩) fun r hr => ?_).trans Finset.card_image_le
  obtain ⟨hin, r₂, hr₂, hout⟩ := exists_rules_of_mem_elimUnitRules hr
  exact Finset.mem_image.mpr ⟨(r.input, r₂),
    Finset.mem_product.mpr ⟨Finset.mem_image.mpr hin, hr₂⟩, by rw [hout]⟩

private theorem derives_of_elimUnitRules [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] {u v : List (Symbol T g.NT)}
    (h : (⟨g.NT, g.initial, elimUnitRules g⟩ : ContextFreeGrammar T).Derives u v) :
    g.Derives u v := by
  induction h with
  | refl => exact .refl _
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨_, B, hAB, hBr⟩ := mem_elimUnitRules.mp hr
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hstep : g.Derives [.nonterminal r.input] r.output :=
      (derives_of_unitReach hAB).trans_produces
        (produces_nonterminal_iff.mpr ⟨⟨B, r.output⟩, hBr, rfl, rfl⟩)
    exact ih.trans (by
      simpa only [List.append_assoc] using
        Derives.append_left (Derives.append_right hstep q) p)

private theorem elimUnitRules_derives_of_derives [DecidableEq T] {g : ContextFreeGrammar T}
    [DecidableEq g.NT] {u : List (Symbol T g.NT)} {w : List T}
    (h : g.Derives u (w.map .terminal)) :
    (⟨g.NT, g.initial, elimUnitRules g⟩ : ContextFreeGrammar T).Derives u (w.map .terminal) := by
  let g' : ContextFreeGrammar T := ⟨g.NT, g.initial, elimUnitRules g⟩
  change g'.Derives u (w.map .terminal)
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl _
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    by_cases hunit : ∃ C, r.output = [.nonterminal C]
    · obtain ⟨C, hC⟩ := hunit
      rw [hC] at ih
      obtain ⟨wpq, wq, hwpq, hwq, heq1⟩ := ih.append_split
      obtain ⟨wp, wc, hwp, hwc, heq2⟩ := hwpq.append_split
      have hterm : ∀ s ∈ wc, ∃ a, s = .terminal a := fun s hs => by
        have : s ∈ w.map Symbol.terminal := by simp [heq1, heq2, hs]
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp this
        exact ⟨a, rfl⟩
      rcases derives_nonterminal_iff.mp hwc with hwc_eq | ⟨r', hr', hrin, hder'⟩
      · obtain ⟨a, ha⟩ := hterm (.nonterminal C) (by simp [hwc_eq])
        cases ha
      · obtain ⟨hnu, B, hCB, hBr⟩ := mem_elimUnitRules.mp hr'
        have hstep : UnitStep g r.input C := by
          cases r with
          | mk inp out =>
            simp only at hC
            subst hC
            exact hr
        have hrule : ⟨r.input, r'.output⟩ ∈ g'.rules :=
          mem_elimUnitRules.mpr ⟨hnu, B, Relation.ReflTransGen.head hstep (hrin ▸ hCB), hBr⟩
        have hA : g'.Derives [.nonterminal r.input] wc :=
          (produces_nonterminal_iff.mpr ⟨_, hrule, rfl, rfl⟩).trans_derives hder'
        rw [heq1, heq2]
        exact (hwp.append hA).append hwq
    · push Not at hunit
      have hrule : r ∈ g'.rules :=
        mem_elimUnitRules.mpr ⟨hunit, r.input, .refl, by cases r; exact hr⟩
      exact Produces.trans_derives
        ⟨r, hrule, ContextFreeRule.rewrites_of_exists_parts r p q⟩ ih

/-- Effective elimination of unit rules (`A → B`) from `g`, preserving `g.language`. -/
abbrev elimUnit [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    ContextFreeGrammar T where
  NT := g.NT
  initial := g.initial
  rules := elimUnitRules g

/-- `elimUnit g` has no unit rules. -/
theorem elimUnit_output_ne_nonterminal [DecidableEq T] (g : ContextFreeGrammar T)
    [DecidableEq g.NT] {r : ContextFreeRule T (elimUnit g).NT} (hr : r ∈ (elimUnit g).rules)
    (C : (elimUnit g).NT) : r.output ≠ [.nonterminal C] :=
  (mem_elimUnitRules.mp hr).1 C

/-- Eliminating unit rules from an `ε`-free grammar yields a proper grammar. -/
theorem isProper_elimUnit [DecidableEq T] {g : ContextFreeGrammar T} [DecidableEq g.NT]
    (hne : ∀ r ∈ g.rules, r.output ≠ []) : IsProper (elimUnit g) := fun r hr =>
  ⟨let ⟨_, B, _, hBr⟩ := mem_elimUnitRules.mp hr; hne ⟨B, r.output⟩ hBr,
    elimUnit_output_ne_nonterminal g hr⟩

/-- Eliminating unit rules preserves the generated language. -/
theorem language_elimUnit [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (elimUnit g).language = g.language := by
  ext w
  exact ⟨derives_of_elimUnitRules, elimUnitRules_derives_of_derives⟩

/-- Effective conversion of an arbitrary context-free grammar into a proper grammar generating its
nonempty words (`elimNil` followed by `elimUnit`). -/
abbrev toProper [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    ContextFreeGrammar T :=
  elimUnit (elimNil g)

/-- `toProper g` is always a proper grammar. -/
theorem isProper_toProper [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    IsProper (toProper g) :=
  isProper_elimUnit (fun _ hr => elimNil_output_ne_nil g hr)

/-- `toProper g` generates exactly the nonempty words of `g.language`. -/
theorem language_toProper [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] :
    (toProper g).language = g.language \ {[]} := by
  rw [language_elimUnit, language_elimNil]

/-- Every context-free grammar admits a proper grammar generating its nonempty words
([Autebert, Berstel and Boasson, Section 1.1][AutebertBerstelBoasson1997]). -/
theorem exists_proper_sdiff_nil (g : ContextFreeGrammar T) :
    ∃ g' : ContextFreeGrammar T, IsProper g' ∧ g'.language = g.language \ {[]} := by
  classical
  exact ⟨toProper g, isProper_toProper g, language_toProper g⟩

end Properize

end Cslib.ForMathlib.ContextFreeGrammar

namespace Cslib

open Cslib.ForMathlib.Symbol

variable {T : Type*}

/-- A grammar in Chomsky normal form is proper if and only if it has no `S → ε` rule. -/
theorem ChomskyNormalFormGrammar.isProper_toCFG_iff (G : ChomskyNormalFormGrammar T) :
    Cslib.ForMathlib.ContextFreeGrammar.IsProper G.toCFG ↔ G.nilRule = false := by
  constructor
  · intro h
    cases hn : G.nilRule
    · rfl
    · exact absurd rfl (h ⟨G.initial, []⟩ (G.mem_toCFG_rules.mpr (Or.inr ⟨hn, rfl⟩))).1
  · intro hn r hr
    rcases G.mem_toCFG_rules.mp hr with ⟨r', _, rfl⟩ | ⟨hn', _⟩
    · cases r' <;> simp [ChomskyNormalFormRule.output]
    · simp [hn] at hn'

/-! ### Converting proper rules to Chomsky normal form (`nilRule = false`) -/

/-- Nonterminals of the Chomsky normal form grammar built by `properRulesToCNF` from rules over
nonterminals `N`. Indexing auxiliary terminal and binarization nonterminals by rule and position
numbers keeps `ProperCNFNT N : Type` independent of the universe of terminals `T`. -/
inductive ProperCNFNT (N : Type)
  /-- An original nonterminal `A : N`. -/
  | var (A : N)
  /-- Auxiliary nonterminal isolating the terminal at position `symIdx` of rule `ruleIdx`. -/
  | term (ruleIdx symIdx : ℕ)
  /-- Auxiliary binarization nonterminal for the suffix starting at `symIdx` of rule `ruleIdx`. -/
  | tail (ruleIdx symIdx : ℕ)
deriving DecidableEq, Repr

private def atomNT {N : Type} (i j : ℕ) : Symbol T N → ProperCNFNT N
  | .nonterminal B => .var B
  | .terminal _ => .term i j

private def termLeafRules {N : Type} (i : ℕ) :
    ℕ → List (Symbol T N) → List (ChomskyNormalFormRule T (ProperCNFNT N))
  | _, [] => []
  | j, .nonterminal _ :: rest => termLeafRules i (j + 1) rest
  | j, .terminal a :: rest => .leaf (.term i j) a :: termLeafRules i (j + 1) rest

private def binarizeChain {N : Type} (i : ℕ) (lhs : ProperCNFNT N) (j : ℕ) :
    Symbol T N → Symbol T N → List (Symbol T N) → List (ChomskyNormalFormRule T (ProperCNFNT N))
  | s₀, s₁, [] => [.node lhs (atomNT i j s₀) (atomNT i (j + 1) s₁)]
  | s₀, s₁, s₂ :: rest =>
    .node lhs (atomNT i j s₀) (.tail i (j + 1)) ::
      binarizeChain i (.tail i (j + 1)) (j + 1) s₁ s₂ rest

private def properRuleToCNF {N : Type} (i : ℕ) (r : ContextFreeRule T N) :
    List (ChomskyNormalFormRule T (ProperCNFNT N)) :=
  match r.output with
  | [] => []
  | [.terminal a] => [.leaf (.var r.input) a]
  | [.nonterminal _] => []
  | s₀ :: s₁ :: rest =>
    binarizeChain i (.var r.input) 0 s₀ s₁ rest ++ termLeafRules i 0 (s₀ :: s₁ :: rest)

private def indexedProperRulesToCNF {N : Type} :
    ℕ → List (ContextFreeRule T N) → List (ChomskyNormalFormRule T (ProperCNFNT N))
  | _, [] => []
  | i, r :: rs => properRuleToCNF i r ++ indexedProperRulesToCNF (i + 1) rs

/-- The list of Chomsky normal form rules constructed by `properRulesToCNF`. -/
def properRulesToCNFRules {N : Type} (rules : List (ContextFreeRule T N)) :
    List (ChomskyNormalFormRule T (ProperCNFNT N)) :=
  indexedProperRulesToCNF 0 rules

/-- Effective conversion of a list of proper context-free rules into a `ChomskyNormalFormGrammar`
with `nilRule = false` (isolating terminals in rules of length `≥ 2` and binarizing rules of
length `≥ 3`). -/
abbrev properRulesToCNF {N : Type} (initial : N) (rules : List (ContextFreeRule T N)) :
    ChomskyNormalFormGrammar T where
  NT := ProperCNFNT N
  initial := .var initial
  rules := properRulesToCNFRules rules
  nilRule := false
  initial_notMem_output h := by cases h

/-- `properRulesToCNF` always produces a CNF grammar with `nilRule = false`. -/
@[simp] theorem nilRule_properRulesToCNF {N : Type} (initial : N)
    (rules : List (ContextFreeRule T N)) :
    (properRulesToCNF initial rules).nilRule = false := rfl

private theorem mem_indexedProperRulesToCNF {N : Type} (rs : List (ContextFreeRule T N))
    (base : ℕ) (c : ChomskyNormalFormRule T (ProperCNFNT N)) :
    c ∈ indexedProperRulesToCNF base rs ↔
      ∃ k r, rs[k]? = some r ∧ c ∈ properRuleToCNF (base + k) r := by
  induction rs generalizing base with
  | nil => simp [indexedProperRulesToCNF]
  | cons r rs ih =>
    simp only [indexedProperRulesToCNF, List.mem_append, ih]
    constructor
    · rintro (hc | ⟨k, r', hget, hc⟩)
      · exact ⟨0, r, rfl, by simpa using hc⟩
      · exact ⟨k + 1, r', hget, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc⟩
    · rintro ⟨k, r', hget, hc⟩
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        exact Or.inl (by simpa using hc)
      | succ k =>
        exact Or.inr ⟨k, r', hget, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc⟩

private theorem length_termLeafRules_le {N : Type} (i j : ℕ) (l : List (Symbol T N)) :
    (termLeafRules i j l).length ≤ l.length := by
  fun_induction termLeafRules i j l <;> grind

private theorem length_binarizeChain {N : Type} (i : ℕ) (lhs : ProperCNFNT N) (j : ℕ)
    (s₀ s₁ : Symbol T N) (rest : List (Symbol T N)) :
    (binarizeChain i lhs j s₀ s₁ rest).length = rest.length + 1 := by
  fun_induction binarizeChain i lhs j s₀ s₁ rest <;> grind

private theorem length_properRuleToCNF_le {N : Type} (i : ℕ) (r : ContextFreeRule T N) :
    (properRuleToCNF i r).length ≤ 2 * r.output.length - 1 := by
  unfold properRuleToCNF
  split <;> rename_i h <;> rw [h]
  · simp
  · simp
  · simp
  · rename_i s₀ s₁ rest
    have := length_termLeafRules_le i 0 (s₀ :: s₁ :: rest)
    simp only [List.length_append, List.length_cons, length_binarizeChain] at this ⊢
    omega

/-- A proper rule with a right-hand side of length `k` becomes at most `2 * k - 1` rules in Chomsky
normal form: `k - 1` rules `A → B C` and one rule for each terminal. -/
theorem length_properRulesToCNFRules_le {N : Type} (rules : List (ContextFreeRule T N)) :
    (properRulesToCNFRules rules).length ≤ (rules.map fun r => 2 * r.output.length - 1).sum := by
  unfold properRulesToCNFRules
  generalize 0 = i
  induction rules generalizing i with
  | nil => simp [indexedProperRulesToCNF]
  | cons r rs ih =>
    rw [indexedProperRulesToCNF, List.length_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (length_properRuleToCNF_le i r) (ih (i + 1))

private theorem mem_termLeafRules {N : Type} (i base : ℕ) (l : List (Symbol T N))
    (c : ChomskyNormalFormRule T (ProperCNFNT N)) :
    c ∈ termLeafRules i base l ↔
      ∃ k a, l[k]? = some (.terminal a) ∧ c = .leaf (.term i (base + k)) a := by
  induction l generalizing base with
  | nil => simp [termLeafRules]
  | cons s rest ih =>
    cases s with
    | nonterminal B =>
      simp only [termLeafRules, ih]
      constructor
      · rintro ⟨k, a, hget, hc⟩
        exact ⟨k + 1, a, hget, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc⟩
      · rintro ⟨k, a, hget, hc⟩
        cases k with
        | zero => simp at hget
        | succ k => exact ⟨k, a, hget, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc⟩
    | terminal a =>
      simp only [termLeafRules, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, a', hget, hc⟩)
        · exact ⟨0, a, rfl, by simp⟩
        · exact ⟨k + 1, a', hget, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc⟩
      · rintro ⟨k, a', hget, hc⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Symbol.terminal.injEq] at hget
          subst hget
          exact Or.inl (by simpa using hc)
        | succ k => exact Or.inr ⟨k, a', hget, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hc⟩

/-- Interpretation of auxiliary nonterminals back into sentential forms of the original grammar. -/
private def interpNT {N : Type} (rules : List (ContextFreeRule T N)) :
    ProperCNFNT N → List (Symbol T N)
  | .var A => [.nonterminal A]
  | .term i j =>
    match rules[i]? with
    | some r => match r.output[j]? with | some (.terminal a) => [.terminal a] | _ => []
    | none => []
  | .tail i j =>
    match rules[i]? with
    | some r => r.output.drop j
    | none => []

private def interpWord {N : Type} (rules : List (ContextFreeRule T N))
    (u : List (Symbol T (ProperCNFNT N))) : List (Symbol T N) :=
  u.flatMap fun s => match s with
    | .terminal a => [.terminal a]
    | .nonterminal X => interpNT rules X

private theorem interpNT_atomNT {N : Type} {rules : List (ContextFreeRule T N)}
    {i j : ℕ} {r : ContextFreeRule T N} {s : Symbol T N}
    (hi : rules[i]? = some r) (hj : r.output[j]? = some s) :
    interpNT rules (atomNT i j s) = [s] := by
  cases s with
  | nonterminal B => rfl
  | terminal a => simp [atomNT, interpNT, hi, hj]

private theorem binarizeChain_sound {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} {i j : ℕ} {r : ContextFreeRule T g.NT}
    (hi : rules[i]? = some r) {lhs : ProperCNFNT g.NT} {s₀ s₁ : Symbol T g.NT}
    {rest : List (Symbol T g.NT)} (hdrop : r.output.drop j = s₀ :: s₁ :: rest)
    (hlhs : g.Derives (interpNT rules lhs) (s₀ :: s₁ :: rest))
    {c : ChomskyNormalFormRule T (ProperCNFNT g.NT)}
    (hc : c ∈ binarizeChain i lhs j s₀ s₁ rest) :
    g.Derives (interpNT rules c.input) (interpWord rules c.output) := by
  induction rest generalizing lhs j s₀ s₁ with
  | nil =>
    simp only [binarizeChain, List.mem_singleton] at hc
    subst hc
    have h0 : r.output[j]? = some s₀ := by
      rw [← Nat.add_zero j, ← List.getElem?_drop, hdrop]
      rfl
    have h1 : r.output[j + 1]? = some s₁ := by
      rw [← List.getElem?_drop, hdrop]
      rfl
    change g.Derives (interpNT rules lhs)
      (interpNT rules (atomNT i j s₀) ++ (interpNT rules (atomNT i (j + 1) s₁) ++ []))
    rw [interpNT_atomNT hi h0, interpNT_atomNT hi h1]
    exact hlhs
  | cons s₂ rest ih =>
    simp only [binarizeChain, List.mem_cons] at hc
    have hdrop1 : r.output.drop (j + 1) = s₁ :: s₂ :: rest := by
      have := congrArg List.tail hdrop
      simpa only [List.tail_drop, List.tail_cons] using this
    rcases hc with rfl | hc
    · have h0 : r.output[j]? = some s₀ := by
        rw [← Nat.add_zero j, ← List.getElem?_drop, hdrop]
        rfl
      change g.Derives (interpNT rules lhs)
        (interpNT rules (atomNT i j s₀) ++ (interpNT rules (.tail i (j + 1)) ++ []))
      rw [interpNT_atomNT hi h0]
      simpa only [interpNT, hi, hdrop1, List.append_nil, List.singleton_append] using hlhs
    · exact ih hdrop1 (by simp only [interpNT, hi, hdrop1]; exact .refl _) hc

private theorem properRulesToCNF_sound {g : ContextFreeGrammar T}
    {rules : List (ContextFreeRule T g.NT)} (hrules : ∀ r ∈ rules, r ∈ g.rules)
    {u v : List (Symbol T (ProperCNFNT g.NT))}
    (h : (properRulesToCNF g.initial rules).toCFG.Derives u v) :
    g.Derives (interpWord rules u) (interpWord rules v) := by
  induction h with
  | refl => exact .refl _
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    rcases (properRulesToCNF g.initial rules).mem_toCFG_rules.mp hr with
      ⟨c, hc, rfl⟩ | ⟨hn, _⟩
    · obtain ⟨i, r₀, hi, hci⟩ := (mem_indexedProperRulesToCNF rules 0 c).mp hc
      simp only [Nat.zero_add] at hci
      have hr₀ : r₀ ∈ g.rules := hrules r₀ (List.mem_of_getElem? hi)
      have hstep : g.Derives (interpNT rules c.input) (interpWord rules c.output) := by
        cases hout : r₀.output with
        | nil => simp [properRuleToCNF, hout] at hci
        | cons s₀ rest₀ =>
          cases rest₀ with
          | nil =>
            cases s₀ with
            | nonterminal _ => simp [properRuleToCNF, hout] at hci
            | terminal a =>
              simp only [properRuleToCNF, hout, List.mem_singleton] at hci
              subst hci
              exact ContextFreeGrammar.Produces.single <|
                ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r₀, hr₀, rfl, hout.symm⟩
          | cons s₁ rest =>
            simp only [properRuleToCNF, hout, List.mem_append] at hci
            rcases hci with hbin | hterm
            · exact binarizeChain_sound hi (lhs := .var r₀.input) (by simp [hout])
                (ContextFreeGrammar.Produces.single <|
                  ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨r₀, hr₀, rfl, hout.symm⟩)
                hbin
            · obtain ⟨k, a, hget, rfl⟩ := (mem_termLeafRules i 0 _ c).mp hterm
              simp only [Nat.zero_add, ChomskyNormalFormRule.input, ChomskyNormalFormRule.output,
                interpNT, interpWord, hi, hout, hget, List.flatMap_cons, List.flatMap_nil,
                List.append_nil]
              exact .refl _
      refine ih.trans ?_
      simpa only [ChomskyNormalFormRule.input_toContextFreeRule,
        ChomskyNormalFormRule.output_toContextFreeRule, interpWord, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using
        ContextFreeGrammar.Derives.append_left
          (ContextFreeGrammar.Derives.append_right hstep (interpWord rules q))
          (interpWord rules p)
    · cases hn

private theorem binarizeChain_complete {N : Type} {initial : N}
    {rules : List (ContextFreeRule T N)} {i j : ℕ} {lhs : ProperCNFNT N}
    {s₀ s₁ : Symbol T N} {rest : List (Symbol T N)}
    (hbin : ∀ c ∈ binarizeChain i lhs j s₀ s₁ rest,
      c ∈ (properRulesToCNF initial rules).rules)
    (hterm : ∀ k a, (s₀ :: s₁ :: rest)[k]? = some (.terminal a) →
      ChomskyNormalFormRule.leaf (.term i (j + k)) a ∈
        (properRulesToCNF initial rules).rules) :
    (properRulesToCNF initial rules).toCFG.Derives [.nonterminal lhs]
      ((s₀ :: s₁ :: rest).map (mapNT ProperCNFNT.var)) := by
  let G := properRulesToCNF initial rules
  have hatom : ∀ (k : ℕ) (s : Symbol T N), (s₀ :: s₁ :: rest)[k]? = some s →
      G.toCFG.Derives [.nonterminal (atomNT i (j + k) s)] [mapNT ProperCNFNT.var s] := by
    intro k s hs
    cases s with
    | nonterminal B => exact .refl _
    | terminal a => exact (G.produces_of_mem_rules (hterm k a hs)).single
  induction rest generalizing lhs j s₀ s₁ with
  | nil =>
    have hrule : ChomskyNormalFormRule.node lhs (atomNT i j s₀) (atomNT i (j + 1) s₁) ∈ G.rules :=
      hbin _ (List.mem_singleton_self _)
    have h0 := hatom 0 s₀ rfl
    have h1 := hatom 1 s₁ rfl
    simp only [Nat.add_zero] at h0
    exact (G.produces_of_mem_rules hrule).trans_derives
      (ContextFreeGrammar.Derives.append (u := [.nonterminal _]) (v := [.nonterminal _]) h0 h1)
  | cons s₂ rest ih =>
    have hrule : ChomskyNormalFormRule.node lhs (atomNT i j s₀) (.tail i (j + 1)) ∈ G.rules :=
      hbin _ List.mem_cons_self
    have h0 := hatom 0 s₀ rfl
    simp only [Nat.add_zero] at h0
    have htail := ih (lhs := .tail i (j + 1)) (j := j + 1) (s₀ := s₁) (s₁ := s₂)
      (fun c hc => hbin c (List.mem_cons_of_mem _ hc))
      (fun k a hk => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hterm (k + 1) a hk)
      (fun k s hs => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hatom (k + 1) s hs)
    exact (G.produces_of_mem_rules hrule).trans_derives
      (ContextFreeGrammar.Derives.append (u := [.nonterminal _]) (v := [.nonterminal _]) h0 htail)

private theorem properRulesToCNF_complete {g : ContextFreeGrammar T}
    (hg : Cslib.ForMathlib.ContextFreeGrammar.IsProper g)
    {rules : List (ContextFreeRule T g.NT)} (hmem : ∀ r ∈ g.rules, r ∈ rules)
    {u v : List (Symbol T g.NT)} (h : g.Derives u v) :
    (properRulesToCNF g.initial rules).toCFG.Derives
      (u.map (mapNT ProperCNFNT.var)) (v.map (mapNT ProperCNFNT.var)) := by
  induction h with
  | refl => exact .refl _
  | tail _ hp ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨i, hi_lt, hi⟩ := List.getElem_of_mem (hmem r hr)
    have hget : rules[i]? = some r := List.getElem?_eq_some_iff.mpr ⟨hi_lt, hi⟩
    have hstep : (properRulesToCNF g.initial rules).toCFG.Derives
        [.nonterminal (.var r.input)] (r.output.map (mapNT ProperCNFNT.var)) := by
      have hprop := hg r hr
      match hout : r.output with
      | [] => exact absurd hout hprop.1
      | [.nonterminal B] => exact absurd hout (hprop.2 B)
      | [.terminal a] =>
        have hleaf : ChomskyNormalFormRule.leaf (.var r.input) a ∈
            (properRulesToCNF g.initial rules).rules :=
          (mem_indexedProperRulesToCNF rules 0 _).mpr ⟨i, r, hget, by simp [properRuleToCNF, hout]⟩
        exact ((properRulesToCNF g.initial rules).produces_of_mem_rules hleaf).single
      | s₀ :: s₁ :: rest =>
        refine binarizeChain_complete (initial := g.initial) (rules := rules)
          (i := i) (j := 0) (lhs := .var r.input) (s₀ := s₀) (s₁ := s₁) (rest := rest) ?_ ?_
        · intro c hc
          exact (mem_indexedProperRulesToCNF rules 0 c).mpr
            ⟨i, r, hget, by simp [properRuleToCNF, hout, hc]⟩
        · intro k a hk
          exact (mem_indexedProperRulesToCNF rules 0 _).mpr
            ⟨i, r, hget, by
              simp only [properRuleToCNF, hout, Nat.zero_add]
              exact List.mem_append_right _
                ((mem_termLeafRules i 0 _ _).mpr ⟨k, a, hk, by simp⟩)⟩
    refine ih.trans ?_
    simpa only [List.map_append, List.map_singleton, mapNT_nonterminal,
      List.append_assoc] using
      ContextFreeGrammar.Derives.append_left
        (ContextFreeGrammar.Derives.append_right hstep (q.map (mapNT ProperCNFNT.var)))
        (p.map (mapNT ProperCNFNT.var))

/-- When `rules` enumerates the rules of a proper grammar `g`, `properRulesToCNF g.initial rules`
is a `ChomskyNormalFormGrammar` with `nilRule = false` generating `g.language`. -/
theorem language_properRulesToCNF {g : ContextFreeGrammar T}
    (hg : Cslib.ForMathlib.ContextFreeGrammar.IsProper g)
    {rules : List (ContextFreeRule T g.NT)} (hiff : ∀ r, r ∈ rules ↔ r ∈ g.rules) :
    (properRulesToCNF g.initial rules).toCFG.language = g.language := by
  ext w
  simp only [ContextFreeGrammar.mem_language_iff]
  change (properRulesToCNF g.initial rules).toCFG.Derives
      [.nonterminal (.var g.initial)] (w.map Symbol.terminal) ↔ _
  constructor
  · intro hw
    have h := properRulesToCNF_sound (fun r hr => (hiff r).mp hr) hw
    simp only [interpWord] at h
    rw [Symbol.flatMap_terminal_eq _ (by intro _; rfl)] at h
    simpa only [interpNT, List.flatMap_cons, List.flatMap_nil, List.append_nil] using h
  · intro hw
    have h := properRulesToCNF_complete hg (fun r hr => (hiff r).mpr hr) hw
    simpa only [map_mapNT_terminal, List.map_singleton, mapNT_nonterminal] using h

end Cslib

namespace Cslib.ForMathlib.ContextFreeGrammar

/-- Every proper context-free grammar admits an equivalent `ChomskyNormalFormGrammar` with
`nilRule = false`. -/
theorem exists_cnf_of_isProper {T : Type*} (g : ContextFreeGrammar T) (hg : IsProper g) :
    ∃ G : Cslib.ChomskyNormalFormGrammar T, G.nilRule = false ∧ G.toCFG.language = g.language := by
  classical
  refine ⟨Cslib.properRulesToCNF g.initial g.rules.toList, Cslib.nilRule_properRulesToCNF _ _, ?_⟩
  exact Cslib.language_properRulesToCNF hg (fun _ => Finset.mem_toList)

end Cslib.ForMathlib.ContextFreeGrammar
