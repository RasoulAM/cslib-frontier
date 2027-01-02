/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Local

/-!
# Source invariants for majority-w clause exchange
-/

@[expose] public section

/-! The exchange invariant. A clause in the bank can be read under every
majority section, not just the section chosen at publication. -/
namespace Cslib.Logic.PL.CoupledFlow.Majority
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
variable {w : ℕ} {I J : Type} [Fintype I] {d r : ℕ} {K : Type} [Field K]
  {H : I → Finset J} {F : Set (Pattern I d)}
open Pin
variable {a b : Pin w I d} {P C : Msg w I} {Γ : Set (Msg w I)}

open Classical in
/-- Initial sets of the refutation certifying a publication. Each row or
earlier clause can be used together with the path and the temporary pins. -/
def Sources (H : I → Finset J) (P C : Msg w I) (Γ : Set (Msg w I)) :
    Set (Set (Word w I)) :=
  (fun R : Set (Word w I) => {y | Holds P y ∧ Holds C y ∧ y ∈ R}) ''
    {R | R = Set.univ ∨
      (∃ j, (incidentAt H j).Nonempty ∧ R = {y | tally (incidentAt H j) (decode y) = 1}) ∨
      ∃ T ∈ Γ, R = {y | ¬Holds T y}}

open Classical in
/-- At a threatened publication the path and proposed falsifying assignment
are pinned in full on a safe extension of the global pruning. -/
structure Context (H : I → Finset J) (F : Set (Pattern I d)) (a b : Pin w I d)
    (P C : Msg w I) (Γ : Set (Msg w I)) (r : ℕ) : Prop where
  stable : Stable H F
  width : ∀ j, #(incidentAt H j) ≤ 3
  room : 12 * r ≤ d
  pos : 0 < r
  size : #b.vars ≤ 5 * r
  live : safe F b
  ext : Ext a b
  path : Hit b P
  clause : Hit b C
  bank : Respects F a P Γ
  small : ∀ T ∈ Γ, Pin.Narrow a r T
open Classical in
/-- `x` and `y` agree on every copy of every block in `U`. -/
def agree (U : Finset I) (x y : Word w I) :=
  ∀ v : Raw w I, v.1 ∈ U → x v = y v

omit [Fintype I] in
open Classical in
theorem agree.put {U : Finset I} {x y : Word w I} (h : agree U x y) (b : Pin w I d) :
    agree U (b.put x) (b.put y) := by
  intro v hv
  simp [Pin.put,h v hv]

omit [Fintype I] in
open Classical in
theorem agree.holds {U : Finset I} {x y : Word w I} (h : agree U x y) {T : Msg w I}
    (sub : scope T ⊆ U) : Holds T x ↔ Holds T y := by
  have eq (l) (hl : l ∈ T) := h l.1 (sub (mem_image_of_mem (Prod.fst ∘ Prod.fst) hl))
  exact ⟨fun p l hl => (eq l hl).symm.trans (p l hl),
    fun p l hl => (eq l hl).trans (p l hl)⟩

omit [Fintype I] in
open Classical in
theorem agree.decode_eq {U : Finset I} {x y : Word w I} (h : agree U x y) :
    ∀ i ∈ U, decode x i = decode y i :=
  fun i hi => congrArg (majority (bits w)) (funext fun j => h (i,j) hi)

omit [Fintype I] in
open Classical in
private theorem agrees.decode_eq {x : Word w I} (h : b.agrees x) :
    matchesOn b.base (decode x) := agree.decode_eq (U := b.vars) h

omit [Fintype I] in
open Classical in
private theorem decode_put {x : Word w I} {z : I → Bool} (h : decode x = z)
    (hz : matchesOn b.base z) : decode (b.put x) = z := by
  funext i
  by_cases hi : i ∈ b.vars
  · exact (agrees.decode_eq (b.put_agree x) i hi).trans (hz i hi).symm
  simpa only [decode,Pin.put,ite_eq_right hi] using congrFun h i
open Classical in
private theorem Context.earlier (ctx : Context H F a b P C Γ r) {T : Msg w I} (ht : T ∈ Γ)
    (small : #(scope T) ≤ 2 * r) (x : Word w I)
    (hx : Allowed H F b.base (b.vars ∪ scope T) (decode (b.put x))) :
    ¬ Holds T (b.put x) := by
  let U := b.vars ∪ scope T
  have sm : #U ≤ d := (card_union_le _ _).trans (by have := ctx.size; have := ctx.room; omega)
  let c : Pin w I d := ⟨U,sm,b.put x⟩
  have sub : Ext b c := ⟨subset_union_left, b.put_agree x⟩
  have sc : safe F c := fun bad => hx.2.2 _ bad Subset.rfl (fun _ _ => rfl)
  exact fun h => ctx.bank c sc (ctx.ext.trans sub) (ctx.path.mono sub) T ht
    ⟨subset_union_right,h⟩

open Classical in
/-- After pinning b, every source is local in at most 3r blocks and is
satisfied under every section at any allowed completion of those blocks
and the pins. Long earlier clauses are already true on the whole section. -/
private theorem Context.source (ctx : Context H F a b P C Γ r) {R : Set (Word w I)}
    (src : R ∈ Sources H P C Γ) :
    ∃ U : Finset I, #U ≤ 3 * r ∧
      (∀ x y, agree U x y → (b.put x ∈ R ↔ b.put y ∈ R)) ∧
      ∀ x, Allowed H F b.base (b.vars ∪ U) (decode (b.put x)) → b.put x ∈ R := by
  obtain ⟨S,hS,rfl⟩ := src
  have eq (x) : (Holds P (b.put x) ∧ Holds C (b.put x) ∧ b.put x ∈ S) ↔ b.put x ∈ S :=
    ⟨fun h => h.2.2, fun h => ⟨ctx.path.holds (b.put_agree x),ctx.clause.holds (b.put_agree x),h⟩⟩
  simp only [Set.mem_ofPred_eq, eq]
  rcases hS with rfl | ⟨j,hj,rfl⟩ | ⟨T,ht,rfl⟩
  · exact ⟨∅,by simp,fun _ _ _ => Iff.rfl,fun _ _ => trivial⟩
  · refine ⟨incidentAt H j,(ctx.width j).trans (by have := ctx.pos; omega),?_,
      fun x hx => hx.2.1 j hj subset_union_right⟩
    intro x y he
    have same : tally (incidentAt H j) (decode (b.put x)) =
        tally (incidentAt H j) (decode (b.put y)) := by
      exact congrArg Finset.card (filter_congr fun i hi => by rw [(he.put b).decode_eq i hi])
    simpa only [Set.mem_ofPred_eq] using congrArg (· = 1) same |>.to_iff
  · by_cases sm : #(scope T) ≤ 2 * r
    · exact ⟨scope T,by omega,fun x y h => not_congr ((h.put b).holds Subset.rfl),
        ctx.earlier ht sm⟩
    have vac (x) : ¬Holds T (b.put x) :=
      fun hit => sm (ctx.small T ht _ (ctx.ext.agree (b.put_agree x)) hit)
    exact ⟨∅,by simp,fun x y _ => iff_of_true (vac x) (vac y),fun x _ => vac x⟩

open Classical in
/-- To check an arbitrary new clause, it suffices to rule out small safe
extensions witnessing the path and its falsifying assignment. -/
theorem publish (st : Stable H F) (width : ∀ j, #(incidentAt H j) ≤ 3)
    (room : 12 * r ≤ d) (pos : 0 < r) (ha : #a.vars ≤ r)
    (small : ∀ T ∈ Γ, Pin.Narrow a r T) (val : Respects F a P Γ)
    (hp : Pin.Narrow a r P) (hc : Pin.Narrow a r C)
    (check : ∀ b, Context H F a b P C Γ r → False) :
    Respects F a P (insert C Γ) := by
  intro b ok ext path T hT hit
  rcases Set.mem_insert_iff.mp hT with rfl | old
  · let U := a.vars ∪ scope P ∪ scope T
    have hU : #U ≤ 5 * r := (card_union_le _ _).trans (by
      have := hp _ ext.2 path.2
      have := hc _ ext.2 hit.2
      have := card_union_le a.vars (scope P)
      omega)
    have sub : U ⊆ b.vars := union_subset (union_subset ext.1 path.1) hit.1
    let c : Pin w I d := ⟨U,by omega,b.word⟩
    exact check c ⟨st,width,room,pos,hU,trim st ok U c.small sub,
      ⟨subset_union_left.trans subset_union_left,ext.2⟩,
      ⟨subset_union_right.trans subset_union_left,path.2⟩,⟨subset_union_right,hit.2⟩,val,small⟩
  · exact val b ok ext path T old hit


omit [Fintype I] in
open Classical in
theorem agree.pick {S T : Finset (Raw w I)} {x y : I → Bool} {U : Finset I}
    (h : ∀ i ∈ U, x i = y i) : agree U (pick S T x) (pick S T y) :=
  fun i hi => by simp [Majority.pick, h i.1 hi]

open Classical in
private theorem allowed_sub {S U : Finset I} {x} (sub : S ⊆ U)
    (hx : Allowed H F b.base U x) : Allowed H F b.base S x :=
  ⟨hx.1,fun j hj h => hx.2.1 j hj (h.trans sub),
    fun u hu h => hx.2.2 u hu (h.trans sub)⟩

open Classical in
/-- All functions vanishing on a single source, provided they have a
small block support after the pinning, are licensed under all sections. -/
theorem Context.licensed (ctx : Context H F a b P C Γ r) {R : Set (Word w I)}
    (src : R ∈ Sources H P C Γ) {g : Word w I → K}
    (van : ∀ x ∈ R, g x = 0)
    {V : Finset I} (size : #V ≤ 3 * r)
    (dep : ∀ x y, agree V x y → g (b.put x) = g (b.put y))
    {S : Finset (Raw w I)} (tr : Good S) (T : Finset (Raw w I)) :
    (fun x => g (b.put (pick S T x))) ∈ Local K H F b.base := by
  obtain ⟨U,hu,_,ok⟩ := ctx.source src
  have sm : #(V ∪ (b.vars ∪ U)) ≤ d := (card_union_le _ _).trans (by
    have := card_union_le b.vars U
    have := ctx.size
    have := ctx.room
    omega)
  refine ⟨_,sm,?_,?_⟩
  · intro x y he
    exact dep _ _ (agree.pick fun i hi => he i (mem_union_left _ hi))
  · intro x hx
    apply van
    apply ok
    rw [decode_put (decode_pick tr T x) hx.1]
    exact allowed_sub subset_union_right hx

open Classical in
/-- In addition to whole sources the semantic engine can directly use
any consequence of one source on up to three blocks, and every prior
clause by itself. This includes all CNF expansions of individual rows,
all path and assumption units, and bank entries of arbitrary width. -/
def Initial (H : I → Finset J) (P C : Msg w I) (Γ : Set (Msg w I)) :
    Set (Set (Word w I)) :=
  {R | (∃ Q ∈ Sources H P C Γ, Q ⊆ R) ∧
    (R ∈ Sources H P C Γ ∨
     (∃ U : Finset I, #U ≤ 3 ∧ ∀ x y, agree U x y → (x ∈ R ↔ y ∈ R)) ∨
     ∃ T ∈ Γ, R = {x | ¬Holds T x})}
open Classical in
theorem Context.initial_dep (ctx : Context H F a b P C Γ r) {R : Set (Word w I)}
    (src : R ∈ Initial H P C Γ) :
    ∃ U : Finset I, #U ≤ 3 * r ∧ ∀ x y, agree U x y → (b.put x ∈ R ↔ b.put y ∈ R) := by
  rcases src.2 with full | ⟨U,hu,h⟩ | ⟨T,ht,rfl⟩
  · obtain ⟨U,hu,dep,_⟩ := ctx.source full
    exact ⟨U,hu,dep⟩
  · exact ⟨U,by have := ctx.pos; omega,fun _ _ g => h _ _ (g.put b)⟩
  · by_cases sm : #(scope T) ≤ 2 * r
    · exact ⟨scope T,by omega,fun x y h => not_congr ((h.put b).holds Subset.rfl)⟩
    have vac (x) : ¬Holds T (b.put x) :=
      fun hit => sm (ctx.small T ht _ (ctx.ext.agree (b.put_agree x)) hit)
    exact ⟨∅,by simp,fun x y _ => iff_of_true (vac x) (vac y)⟩
open Classical in
theorem earlier_initial {T : Msg w I} (ht : T ∈ Γ) :
    {x | ¬Holds T x} ∈ Initial H P C Γ :=
  ⟨⟨_,⟨_,.inr (.inr ⟨T,ht,rfl⟩),rfl⟩,fun _ h => h.2.2⟩,
    .inr (.inr ⟨T,ht,rfl⟩)⟩

open Classical in
/-- An arbitrary clause on a single decoded row, licensed by that row. -/
theorem row_initial (width : ∀ j, #(incidentAt H j) ≤ 3)
    {j : J} (hj : (incidentAt H j).Nonempty) {T : Msg w I}
    (uses : scope T ⊆ incidentAt H j)
    (ok : ∀ x, tally (incidentAt H j) (decode x) = 1 → ¬Holds T x) :
    {x | ¬Holds T x} ∈ Initial H P C Γ :=
  ⟨⟨_,⟨_,.inr (.inl ⟨j,hj,rfl⟩),rfl⟩,fun _ h => ok _ h.2.2⟩,
    .inr (.inl ⟨_,width j,fun _ _ h => not_congr (h.holds uses)⟩)⟩

end
end Cslib.Logic.PL.CoupledFlow.Majority
