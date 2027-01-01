/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Majority.Rank
public import CslibFrontier.Logics.Propositional.Algebraic.CoupledFlow.Exchange
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.Coordinate
import CslibFrontier.Foundations.Data.Finset.FrequentMember
import CslibFrontier.Foundations.Data.Nat.SubPow

/-!
# Whole-block pinning and local hardness on majority-w lifts
-/

@[expose] public section

/-! Pin whole blocks in the lifted system. Saturation, realization, and
the Boolean-to-formal proof bridge come from Frontier's Exchange proof. -/
namespace Cslib.Logic.PL.CoupledFlow.Majority
noncomputable section
open Finset Cslib Cslib.BitString Cslib.Logic.PL Cslib.Logic.PL.PC
open Cslib.Logic.PL.CoupledFlow Cslib.Logic.PL.SemanticPC
variable {w : ℕ} {I J : Type} [Fintype I] {d r : ℕ} {K : Type} [Field K]
  {H : I → Finset J} {F : Set (Pattern I d)}

open MvPolynomial

open Classical in
/-- All functions vanishing on the legal views of a small base scope. -/
def Local (K : Type) [Field K] (H : I → Finset J) (F : Set (Pattern I d)) (b : Pattern I d) :
    Set ((I → Bool) → K) :=
  {f | ∃ U : Finset I, #U ≤ d ∧ DependsOn f U ∧ ∀ x, Allowed H F b U x → f x = 0}
open Classical in
theorem local_hard (st : Stable H F) {b : Pattern I d} (ok : b ∉ F) :
    (1 : (I → Bool) → K) ∉ cubeDerivable (Local K H F b) d := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain ⟨x, hx⟩ := realizePattern st ok ∅ (by simp)
    intro der
    have zero : cubeDerivable (Local K H F b) 0 ≤ ⊥ := by
      refine cubeDerivable_le (fun f ⟨U, hu, dep, van⟩ _ => ?_) (fun _ p hp _ => by
        rw [Submodule.mem_bot] at hp ⊢
        rw [hp, mul_zero])
      obtain rfl := card_eq_zero.mp (Nat.le_zero.mp hu)
      rw [Submodule.mem_bot]
      funext y
      rw [show f y = f x from dep (by simp), van x hx]
      rfl
    exact one_ne_zero (congrFun ((Submodule.mem_bot K).mp (zero der)) x)
  intro der
  let L := Local K H F b
  obtain ⟨S,sub,span⟩ := (Submodule.fg_span_iff_fg_span_finset_subset L).mp
    (IsNoetherian.noetherian (R := K) (Submodule.span K L))
  have pick (i : ↥S) : ∃ f : MvPolynomial I K, Input H F b f ∧
      f.totalDegree ≤ d ∧ evalCubeHom I K f = i.val := by
    obtain ⟨U,hu,dep,van⟩ := sub i.property
    have low := mem_lowDegree_of_dependsOn dep hu
    rw [lowDegree_eq_map_restrictTotalDegree] at low
    obtain ⟨p,hp,e⟩ := low
    have ev : evalCubeHom I K p = i.val := e
    have point (x) : eval (fieldBit K ∘ x) p = i.val x := by
      rw [← ev, evalCubeHom_apply]
      rfl
    refine ⟨p, ⟨U,by omega,?_,?_⟩,(mem_restrictTotalDegree _ _ _).mp hp,ev⟩
    · intro x y he
      rw [point,point]; exact dep he
    · intro x hx
      rw [point]; exact van x hx
  choose g hg using pick
  let ps := S.attach.toList.map g
  let A := evalCubeHom I K '' {f | f ∈ ps}
  have le : cubeDerivable L d ≤ cubeDerivable A d := by
    refine cubeDerivable_le (fun f hf _ => ?_) (fun i p hp h => bitVal_mul_mem_cubeDerivable hp h)
    have mem : f ∈ Submodule.span K (S : Set ((I → Bool) → K)) := by
      rw [← span]; exact Submodule.subset_span hf
    refine (Submodule.span_le.mpr ?_ : Submodule.span K (S : Set ((I → Bool) → K)) ≤
      cubeDerivable A d) mem
    intro t ht
    let i : ↥S := ⟨t,ht⟩
    obtain ⟨U,hu,dep,_⟩ := sub ht
    exact mem_cubeDerivable_of_mem ⟨g i,List.mem_map.mpr ⟨i,by simp,rfl⟩,(hg i).2.2⟩
      (mem_lowDegree_of_dependsOn dep hu)
  apply ok
  apply st
  refine Reject.pc K (ps ++ Algebraic.boolAxioms I K) ?_
    ((PC.RefutableInDegree.of_one_mem_cubeDerivable ?_ (le der)).mono (List.Subset.refl _)
      (by omega))
  · intro f hf
    rcases List.mem_append.mp hf with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (hg i).1
    obtain ⟨i,rfl⟩ := Algebraic.mem_boolAxioms.mp h
    exact boolean_input hd i
  · intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact (hg i).2.1.trans (by omega)
open Classical in
/-- A term over the lifted variables: a set of literals, read as their conjunction
(see `Holds`). -/
abbrev Msg (w : ℕ) (I : Type) := Finset (Literal (Raw w I))

open Classical in
/-- The blocks that `T` mentions, including blocks that are already pinned. -/
def scope (T : Msg w I) := T.image (Prod.fst ∘ Prod.fst)

omit [Fintype I] in
open Classical in
private theorem scope_mem {T : Msg w I} {l} (h : l ∈ T) : l.1.1 ∈ scope T :=
  mem_image.mpr ⟨l,h,rfl⟩

open Classical in
/-- Pin all coordinates of selected blocks. -/
structure Pin (w : ℕ) (I : Type) (d : ℕ) where
  /-- Pinned blocks, named by their original variables. -/
  vars : Finset I
  small : #vars ≤ d
  /-- Values of the lifted variables; only the copies in pinned blocks are read. -/
  word : Word w I

namespace Pin
variable {a b c : Pin w I d} {T : Msg w I}
open Classical in
/-- The pattern on the original variables: each pinned block with the majority value of
its copies. -/
def base (a : Pin w I d) : Pattern I d := ⟨a.vars,a.small,decode a.word⟩
open Classical in
/-- The base pattern of the pin is not among the patterns `F`. -/
def safe (F : Set (Pattern I d)) (a : Pin w I d) := a.base ∉ F
open Classical in
/-- `x` agrees with the pin on every copy of every pinned block. -/
def agrees (a : Pin w I d) (x : Word w I) :=
  ∀ v : Raw w I, v.1 ∈ a.vars → x v = a.word v
open Classical in
/-- `b` extends `a`: it pins every block that `a` pins, with the same values. -/
def Ext (a b : Pin w I d) := a.vars ⊆ b.vars ∧ a.agrees b.word
open Classical in
/-- The term `T` mentions only pinned blocks and holds under the pinned values. -/
def Hit (a : Pin w I d) (T : Msg w I) := scope T ⊆ a.vars ∧ Holds T a.word
open Classical in
/-- If some assignment that agrees with the pin satisfies `T`, then `T` mentions at most
`2 * r` blocks. -/
def Narrow (a : Pin w I d) (r : ℕ) (T : Msg w I) :=
  ∀ x, a.agrees x → Holds T x → #(scope T) ≤ 2 * r
open Classical in
/-- No safe extension of `a` that hits the path term `P` hits a term of the bank `Γ`. -/
def Respects (F : Set (Pattern I d)) (a : Pin w I d) (P : Msg w I) (Γ : Set (Msg w I)) :=
  ∀ b, safe F b → Ext a b → Hit b P → ∀ T ∈ Γ, ¬Hit b T
open Classical in
/-- Overwrite `x` with the pinned values on the pinned blocks. -/
def put (a : Pin w I d) (x : Word w I) (v : Raw w I) :=
  if v.1 ∈ a.vars then a.word v else x v

omit [Fintype I] in
open Classical in
theorem Ext.agree {x : Word w I} (e : Ext a b) (hx : b.agrees x) : a.agrees x :=
  fun i hi => (hx i (e.1 hi)).trans (e.2 i hi)

omit [Fintype I] in
open Classical in
theorem Ext.trans (e : Ext a b) (h : Ext b c) : Ext a c :=
  ⟨e.1.trans h.1,e.agree h.2⟩

omit [Fintype I] in
open Classical in
theorem put_agree (a : Pin w I d) (x : Word w I) : a.agrees (a.put x) :=
  fun v hv => by simp [put,hv]

omit [Fintype I] in
open Classical in
theorem Hit.holds {x : Word w I} (p : Hit b T) (h : b.agrees x) : Holds T x :=
  fun _ hl => (h _ (p.1 (scope_mem hl))).trans (p.2 _ hl)

omit [Fintype I] in
open Classical in
theorem Hit.mono (p : Hit b T) (h : Ext b c) : Hit c T :=
  ⟨p.1.trans h.1,p.holds h.2⟩

omit [Fintype I] in
open Classical in
theorem Hit.erase {P : Msg w I} {l} (p : Hit b (insert l P)) : Hit b P := by
  refine ⟨(image_mono (fun x : Literal (Raw w I) => x.1.1) (subset_insert l P)).trans p.1,
    fun v hv => p.2 v (mem_insert_of_mem hv)⟩
open Classical in
theorem trim (st : Stable H F) (hb : safe F b) (S : Finset I)
    (small : #S ≤ d) (sub : S ⊆ b.vars) : safe F (⟨S,small,b.word⟩ : Pin w I d) :=
  restrict_safe hb S small sub st

open Classical in
/-- An arbitrary chosen raw coordinate in a new block can be set either
way while respecting some legal base extension, even at a forced base bit. -/
private theorem grow (hw : 0 < w) (st : Stable H F) (ha : safe F a) (room : #a.vars < d)
    (v : Raw w I) (free : v.1 ∉ a.vars) (bit : Bool) :
    ∃ b, safe F b ∧ Ext a b ∧ #b.vars ≤ #a.vars + 1 ∧ v.1 ∈ b.vars ∧ b.word v = bit := by
  have sm : #(insert v.1 a.vars) ≤ d := (card_insert_le _ _).trans room
  obtain ⟨x,hx⟩ := realizePattern st ha (insert v.1 a.vars) (by omega)
  let y (u : Raw w I) := if u.1 ∈ a.vars then a.word u else if u.2 = v.2 then bit else x u.1
  let b : Pin w I d := ⟨insert v.1 a.vars,sm,y⟩
  have ext : Ext a b := ⟨subset_insert _ _,fun i hi => by simp [b,y,hi]⟩
  refine ⟨b,?_,ext,card_insert_le _ _,mem_insert_self _ _,by simp [b,y,free]⟩
  intro bad
  apply hx.2.2 b.base bad Subset.rfl
  intro i hi
  change x i = decode y i
  by_cases h : i ∈ a.vars
  · exact (hx.1 i h).trans (by simp [base,decode,y,h])
  · simpa only [decode,y,ite_eq_right h] using (maj_free hw v.2 bit (x i)).symm

open Classical in
/-- A bit query at any raw coordinate `v` can be answered on a narrow path: some safe
extension `c` of `a` hits the path `P` extended by the answer `(v, bit)`. -/
theorem choose_query (hw : 0 < w) {P : Msg w I} (st : Stable H F) (ha : #a.vars ≤ r)
    (hd : 12 * r ≤ d) (hr : 0 < r) (e : Ext a b) (hb : safe F b) (hp : Hit b P)
    (np : Narrow a r P) (v : Raw w I) :
    ∃ c bit, safe F c ∧ Ext a c ∧ Hit c (insert (v,bit) P) := by
  have le := np _ e.2 hp.2
  let S := a.vars ∪ scope P
  have sm : #S ≤ 3 * r := (card_union_le _ _).trans (by omega)
  let u : Pin w I d := ⟨S,by omega,b.word⟩
  have su : safe F u := trim st hb S u.small (union_subset e.1 hp.1)
  have eu : Ext a u := ⟨subset_union_left, e.2⟩
  have p : Hit u P := ⟨subset_union_right,hp.2⟩
  obtain ⟨c,sc,ec,mem⟩ : ∃ c, safe F c ∧ Ext u c ∧ v.1 ∈ c.vars := by
    by_cases h : v.1 ∈ u.vars
    · exact ⟨u,su,⟨Subset.rfl,fun _ _ => rfl⟩,h⟩
    obtain ⟨c,sc,ec,_,mem,_⟩ := grow hw st su (by change #S < d; omega) v h false
    exact ⟨c,sc,ec,mem⟩
  have step := p.mono ec
  refine ⟨c,c.word v,sc,eu.trans ec,?_,?_⟩
  · rw [scope,image_insert]
    exact insert_subset mem step.1
  · intro l hl
    rcases mem_insert.mp hl with rfl | g
    · rfl
    exact step.2 _ g
open Classical in
private def live (a : Pin w I d) (T : Msg w I) := T.filter fun l => l.1.1 ∉ a.vars
open Classical in
/-- Number of literals over the lifted variables. -/
abbrev amount (w : ℕ) (I : Type) [Fintype I] := Fintype.card (Literal (Raw w I))

open Classical in
/-- Whole-block variant of the frequent-member pruning in Exchange.lean.
The alphabet has 2(2w + 1) literals per original column. -/
theorem prune (hw : 0 < w) (st : Stable H F) (hr : 0 < r) {q : ℕ} (ha : safe F a)
    (budget : #a.vars + q ≤ d) (M : Finset (Msg w I))
    (hs : #M * (amount w I - r) ^ q < amount w I ^ q) (cap : #a.vars + q ≤ r) :
    ∃ b, safe F b ∧ Ext a b ∧ #b.vars ≤ r ∧ ∀ T ∈ M, Narrow b r T := by
  induction q generalizing a M with
  | zero =>
    have : #M = 0 := by simpa using hs
    exact ⟨a,ha,⟨Subset.rfl,fun _ _ => rfl⟩,by omega,by simp [card_eq_zero.mp this]⟩
  | succ q ih =>
    let B := M.filter fun T => ¬Narrow a r T
    by_cases non : B.Nonempty
    · have big (T) (ht : T ∈ B) : r ≤ #(live a T) := by
        have bad := (mem_filter.mp ht).2
        have sub : scope T ⊆ a.vars ∪ scope (live a T) := by
          intro i hi
          obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
          by_cases h : l.1.1 ∈ a.vars
          · exact mem_union_left _ h
          exact mem_union_right _ (scope_mem (mem_filter.mpr ⟨hl,h⟩))
        have le := (card_le_card sub).trans (card_union_le _ _)
        have im : #(scope (live a T)) ≤ #(live a T) := card_image_le
        by_contra! h
        exact bad (fun _ _ _ => by omega)
      obtain ⟨l,_,hl⟩ := Cslib.ForMathlib.Finset.exists_mul_card_le_mul_card_filter_mem
        (A := univ) (f := live a) non (fun T h => ⟨big T h,subset_univ _⟩) hr.ne'
      rw [card_univ] at hl
      let D := B.filter fun T => l ∈ live a T
      have pos : 0 < #(D) :=
        Nat.pos_of_mul_pos_left ((Nat.mul_pos hr non.card_pos).trans_le hl)
      obtain ⟨T,ht⟩ := card_pos.mp pos
      have free := (mem_filter.mp (mem_filter.mp ht).2).2
      obtain ⟨c,hc,ec,sz,pin,opp⟩ := grow hw st ha (by omega) l.1 free (!l.2)
      have bound : #(B \ D) * amount w I ≤ (amount w I - r) * #M := by
        apply le_trans _ (Nat.mul_le_mul_left _ (card_filter_le _ _ : #B ≤ #M))
        rw [card_sdiff_of_subset (filter_subset _ _), Nat.sub_mul, Nat.mul_comm _ (amount w I),
          Nat.mul_comm _ (amount w I), Nat.sub_mul]
        exact tsub_le_tsub_left hl _
      -- Keep the extension relation through recursion.
      obtain ⟨b,hb,ext,size,rest⟩ := ih hc (by omega) _
        (Cslib.ForMathlib.Nat.mul_pow_lt_pow_of_mul_le bound hs) (by omega)
      refine ⟨b,hb,ec.trans ext,size,fun U hU y hy hit => ?_⟩
      by_cases good : Narrow a r U
      · exact good y ((ec.trans ext).agree hy) hit
      have keep : U ∈ B \ D := by
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hU,good⟩,fun gone => ?_⟩
        have hy' := (ext.agree hy) l.1 pin
        have val := hit l (mem_filter.mp (mem_filter.mp gone).2).1
        rw [opp,val] at hy'
        simp at hy'
      exact rest U keep y hy hit
    · exact ⟨a,ha,⟨Subset.rfl,fun _ _ => rfl⟩,by omega,fun T ht =>
        Classical.byContradiction fun h => non ⟨T,mem_filter.mpr ⟨ht,h⟩⟩⟩

end Pin
end
end Cslib.Logic.PL.CoupledFlow.Majority
