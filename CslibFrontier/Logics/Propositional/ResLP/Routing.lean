/-
Copyright (c) 2027 Samuel Schlesinger, Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.ResLP.Local
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.RandomRestriction
public import CslibFrontier.Foundations.Combinatorics.Expander.MultigraphExistence
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Routing a hard local Tseitin system inside an expander

The proof is original. Route two copies of each base edge in separate layers of
a network. An embedding-dependent offset is absorbed before applying the
restriction method of [Kane and Williams][KaneWilliams2016], §3.
A nonlocal surviving atom needs two hits from edges with disjoint endpoints.
The dictionary pays for each atom only once across a DAG.

## Main results

* `Cslib.Logic.PL.ResLP.Tseitin.family`: bounded-degree expanding hosts with a lower
  bound on support cost in a relaxation of the syntactic system.

## References

* [D. Kane and R. Williams, threshold circuit lower bounds][KaneWilliams2016]
-/

open Finset
noncomputable section

open Real Cslib.Multigraph Cslib.Circuits.Boolean.WeightedThreshold

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {Ω ι J : Type*} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι] [Fintype J]

/-- Every successful routing needs a surviving nonlocal atom. At least
half the routing choices must be successful. The offset may depend on the
choice of routing separately for each atom. -/
theorem wire_budget (a : J → ι → ℝ) (θ : J → Ω → ℝ) (B : Ω → Finset ι)
    (ok : Finset Ω) (many : Fintype.card Ω ≤ 2 * ok.card)
    (bad : J → Ω → Prop) [∀ j, DecidablePred (bad j)]
    {p : ℝ}
    (freq : ∀ j, ∀ i ∈ ltfSupport (a j),
      (#{ω : Ω | bad j ω ∧ i ∈ B ω} : ℝ) ≤
        √(#(ltfSupport (a j)) : ℝ) * p * √p * Fintype.card Ω)
    (needed : ∀ ω ∈ ok, ∀ w : ι → Bool, ∃ j,
      bad j ω ∧ ¬ ForcedToConst (ltfEval (a j) (θ j ω)) (B ω) w) :
    1 ≤ 8 * p * √p * ∑ j, (#(ltfSupport (a j)) : ℝ) := by
  classical
  let fail (j : J) (ω : Ω) :=
    if bad j ω then univ.filter fun w : ι → Bool =>
      ¬ ForcedToConst (ltfEval (a j) (θ j ω)) (B ω) w else ∅
  have point (ω : Ω) (hw : ω ∈ ok) :
      (2 : ℝ) ^ Fintype.card ι ≤ ∑ j, (#(fail j ω) : ℝ) := by
    have sub : (univ : Finset (ι → Bool)) ⊆ univ.biUnion (fun j => fail j ω) := by
      intro w _
      obtain ⟨j, hb, hf⟩ := needed ω hw w
      exact mem_biUnion.mpr ⟨j, mem_univ _, by simp [fail, hb, hf]⟩
    have h := (card_le_card sub).trans card_biUnion_le
    rw [card_univ, Fintype.card_fun, Fintype.card_bool] at h
    exact_mod_cast h
  have total : (#ok : ℝ) * (2 : ℝ) ^ Fintype.card ι ≤
      ∑ j, ∑ ω, (#(fail j ω) : ℝ) := by
    rw [sum_comm]
    have hsum := sum_le_sum (s := ok) point
    rw [sum_const, nsmul_eq_mul] at hsum
    exact hsum.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => by positivity))
  have bound (j : J) : (∑ ω, (#(fail j ω) : ℝ)) ≤
      Fintype.card Ω * (2 : ℝ) ^ Fintype.card ι *
      (4 * #(ltfSupport (a j)) * p * √p) := by
    refine le_trans (sum_le_sum ?_)
      ((sum_card_not_forcedToConst_on_event_le (a j) (θ j) B (bad j) (freq j)).trans_eq
      (by
        rw [show 4 * (√(#(ltfSupport (a j)) : ℝ) * p * √p) * √(#(ltfSupport (a j)) : ℝ) =
           4 * #(ltfSupport (a j)) * p * √p by
            linear_combination 4 * p * √p *
              Real.sq_sqrt (show (0 : ℝ) ≤ #(ltfSupport (a j)) by positivity)]))
    intro ω _
    by_cases h : bad j ω <;> simp [fail, h]
  have h := total.trans (sum_le_sum (s := univ) fun j _ => bound j)
  rw [← mul_sum, ← sum_mul, ← sum_mul, ← mul_sum] at h
  have hm : (Fintype.card Ω : ℝ) ≤ 2 * (#ok : ℝ) := by exact_mod_cast many
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card Ω * (2 : ℝ) ^ Fintype.card ι
    by positivity)
  rw [mul_one]
  linear_combination 2 * h + ((2 : ℝ) ^ Fintype.card ι) * hm

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

abbrev Word (h : ℕ) := Fin h → Bool
abbrev Site (V E : Type) (h : ℕ) := (V ⊕ ((E × Bool) × Fin h)) × Word h
structure Port (E : Type) (h : ℕ) where
  lane : E × Bool
  stage : Fin (h + 1)
  address : Word h
  deriving DecidableEq

def ports (E : Type) (h : ℕ) : ((E × Bool) × Fin (h + 1)) × Word h ≃ Port E h where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun p := ((p.lane, p.stage), p.address)
  left_inv _ := rfl
  right_inv _ := rfl

instance portFintype {E : Type} {h : ℕ} [Fintype E] : Fintype (Port E h) :=
  Fintype.ofEquiv _ (ports E h)

variable {V : Type}

variable {E : Type} {h : ℕ} (g : E → Sym2 V)

def pick (e : E) (i : Fin (h + 1)) (j : Fin h) : V :=
  if j.val < i.val then (g e).out.2 else (g e).out.1

theorem pick_mem (e : E) (i : Fin (h + 1)) (j : Fin h) : pick g e i j ∈ g e := by
  unfold pick
  split
  · exact Sym2.out_snd_mem _
  · exact Sym2.out_fst_mem _

def label (ω : V → Word h) (e : E) (i : Fin (h + 1)) : Word h :=
  fun j => ω (pick g e i j) j

def live (ω : V → Word h) (p : Port E h) : Prop :=
  label g ω p.lane.1 p.stage = p.address

def left (e : E × Bool) (x : Word h) (i : Fin (h + 1)) : Site V E h :=
  Fin.cases (.inl (g e.1).out.1, x)
    (fun j => (.inr (e, j), Function.update x j false)) i

def right (e : E × Bool) (x : Word h) (i : Fin (h + 1)) : Site V E h :=
  Fin.lastCases (.inl (g e.1).out.2, x)
    (fun j => (.inr (e, j), Function.update x j false)) i

def route (p : Port E h) : Sym2 (Site V E h) :=
  s(left g p.lane p.address p.stage, right g p.lane p.address p.stage)

def anchor (ω : V → Word h) (v : V) : Site V E h := (.inl v, ω v)

theorem start (ω : V → Word h) (e : E × Bool) :
    left g e (label g ω e.1 0) 0 = anchor (E := E) ω (g e.1).out.1 := by
  simp only [left, Fin.cases_zero, anchor, Prod.mk.injEq, true_and]
  funext j
  simp [label, pick]

theorem finish (ω : V → Word h) (e : E × Bool) :
    right g e (label g ω e.1 (Fin.last h)) (Fin.last h) =
      anchor (E := E) ω (g e.1).out.2 := by
  simp only [right, Fin.lastCases_last, anchor, Prod.mk.injEq, true_and]
  funext j
  simp [label, pick]

theorem link (ω : V → Word h) (e : E × Bool) (j : Fin h) :
    right g e (label g ω e.1 j.castSucc) j.castSucc =
      left g e (label g ω e.1 j.succ) j.succ := by
  simp only [right, left, Fin.lastCases_castSucc, Fin.cases_succ]
  congr 1
  funext k
  by_cases eq : k = j
  · subst k; simp
  rw [Function.update_of_ne eq, Function.update_of_ne eq]
  have lt : k.val < j.castSucc.val ↔ k.val < j.succ.val := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  unfold label pick
  simp only [lt]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Classical in
def living (ω : V → Word h) : Finset (Port E h) := univ.filter (live g ω)

open Classical in
omit [Fintype E] [DecidableEq E] in
lemma single (p : Port E h) :
    (#{ω : V → Word h | live g ω p} : ℝ) ≤
      (2 ^ h : ℝ)⁻¹ * Fintype.card (V → Word h) := by
  let f (z : {ω : V → Word h // live g ω p} × Word h) : V → Word h :=
    fun v => z.1.val v + z.2
  have inj : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, s⟩ ⟨⟨b, hb⟩, t⟩ eq
    have e : s = t := by
      funext j
      have ex := congrFun (congrFun eq (pick g p.lane.1 p.stage j)) j
      have ey := congrFun (show label g a p.lane.1 p.stage = label g b p.lane.1 p.stage from
        ha.trans hb.symm) j
      simp only [f, Pi.add_apply] at ex
      unfold label at ey
      rw [ey] at ex
      exact add_left_cancel ex
    subst t
    have e : a = b := funext fun v => add_right_cancel (show a v + s = b v + s from congrFun eq v)
    subst b
    rfl
  have hb := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_subtype, show Fintype.card (Word h) = 2 ^ h by
    simp [Word]] at hb
  rw [le_inv_mul_iff₀ (by positivity), mul_comm]
  exact_mod_cast hb

def witness (p q : Port E h) (ω : V → Word h) : Prop :=
  q.lane.1 ∉ patch g p.lane.1 ∧ live g ω p ∧ live g ω q

open Classical in
omit [DecidableEq E] in
lemma joint (p q : Port E h) :
    (#{ω : V → Word h | witness g p q ω} : ℝ) ≤
      ((2 ^ h : ℝ)⁻¹) ^ 2 * Fintype.card (V → Word h) := by
  by_cases dis : q.lane.1 ∈ patch g p.lane.1
  · have no : ∀ ω : V → Word h, ¬witness g p q ω := fun _ h => h.1 dis
    rw [filter_false_of_mem (fun ω _ => no ω), card_empty, Nat.cast_zero]
    positivity
  let f (z : {ω : V → Word h // witness g p q ω} × (Word h × Word h)) : V → Word h :=
    fun v => z.1.val v + if v ∈ g p.lane.1 then z.2.1 else z.2.2
  have inj : Function.Injective f := by
    rintro ⟨⟨a, ha⟩, s, u⟩ ⟨⟨b, hb⟩, t, v⟩ eq
    have e : s = t := by
      funext j
      have ex := congrFun (congrFun eq (pick g p.lane.1 p.stage j)) j
      have ey := congrFun (show label g a p.lane.1 p.stage = label g b p.lane.1 p.stage from
        ha.2.1.trans hb.2.1.symm) j
      simp only [f, ite_eq_left (pick_mem g _ _ _), Pi.add_apply] at ex
      unfold label at ey
      rw [ey] at ex
      exact add_left_cancel ex
    have e' : u = v := by
      funext j
      have no : pick g q.lane.1 q.stage j ∉ g p.lane.1 :=
        fun hp => dis (mem_filter.mpr ⟨mem_univ _, _, hp, pick_mem g _ _ _⟩)
      have ex := congrFun (congrFun eq (pick g q.lane.1 q.stage j)) j
      have ey := congrFun (show label g a q.lane.1 q.stage = label g b q.lane.1 q.stage from
        ha.2.2.trans hb.2.2.symm) j
      simp only [f, ite_eq_right no, Pi.add_apply] at ex
      unfold label at ey
      rw [ey] at ex
      exact add_left_cancel ex
    subst t; subst v
    have e : a = b := funext fun w => add_right_cancel
      (show a w + (if w ∈ g p.lane.1 then s else u) =
        b w + (if w ∈ g p.lane.1 then s else u) from congrFun eq w)
    subst b
    rfl
  have ht := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_subtype,
    show Fintype.card (Word h) = 2 ^ h by simp [Word],←sq] at ht
  rw [inv_pow, le_inv_mul_iff₀ (by positivity), mul_comm]
  exact_mod_cast ht

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin
variable {V E F : Type} {h : ℕ} [DecidableEq V]

/-- The Boolean equality indicator used for a single vertex charge. -/
def delta (a : V) (b : V) := decide (a = b)

def edgeVal (v : V) (e : Sym2 V) (b : Bool) : Bool :=
  if v ∈ e ∧ ¬ e.IsDiag then b else 0

lemma edgeVal_mk (w u v : V) (b : Bool) :
    edgeVal w s(u, v) b = delta w u * b + delta w v * b := by
  by_cases q : u = v
  · subst v; simp [edgeVal, BooleanRing.add_self]
  by_cases a : w = u
  · subst w; simp [edgeVal, delta, q, Bool.mul_eq_and, Bool.add_eq_xor]
  by_cases c : w = v
  · subst w; simp [edgeVal, delta, q, Ne.symm q, Bool.mul_eq_and, Bool.add_eq_xor]
  simp [edgeVal, delta, a, c, Bool.mul_eq_and, Bool.add_eq_xor, Bool.zero_eq_false]

lemma load_eq [Fintype E] (g : E → Sym2 V) (x : E → Bool) (v : V) :
    parityOn (incidence g v) x = ∑ i, edgeVal v (g i) (x i) := by
  rw [parityOn_eq_sum, incidence, sum_filter]; rfl

variable (g : E → Sym2 V)

variable [DecidableEq E]

theorem telescope (ω : V → Word h) (e : E × Bool) (y : Site V E h) (b : Bool) :
    (∑ i : Fin (h + 1), edgeVal y (route g ⟨e, i, label g ω e.1 i⟩) b) =
    delta y (anchor ω (g e.1).out.1) * b +
    delta y (anchor ω (g e.1).out.2) * b := by
  simp only [route, edgeVal_mk, sum_add_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun i =>
    delta y (right g e (label g ω e.1 i) i) * b), start, finish]
  simp only [link]
  rw [←add_assoc, add_assoc _ (∑ i : Fin h, _) (∑ i : Fin h, _), BooleanRing.add_self, add_zero]

lemma anchor_eq (ω : V → Word h) (v w : V) :
    delta (anchor (E := E) ω v) (anchor ω w) = delta v w := by
  by_cases q : v = w
  · subst w; simp [delta]
  · have hne : anchor (E := E) ω v ≠ anchor ω w := by simp [anchor, q]
    simp [delta, hne, q]

variable [Fintype V] [Fintype E] [Fintype F]

def host (bg : F → Sym2 (Site V E h)) : Port E h ⊕ F → Sym2 (Site V E h) :=
  Sum.elim (route g) bg

/-- Logical edge values from pairs of physical bits. -/
@[expose] public def andBits (x : Bits F) (e : F) := x (e, false) && x (e, true)

open Classical in
def place (ω : V → Word h) (u : F → Bool) (w : Port E h → Bool) (z : Bits E) :
    Bits (Port E h ⊕ F)
  | (.inl p, false) => if live g ω p then z p.lane else w p
  | (.inl p, true) => decide (live g ω p)
  | (.inr f, false) => u f
  | (.inr _, true) => true

open Classical in
omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] [Fintype F] in
lemma at_port (ω : V → Word h) (u : F → Bool) (w : Port E h → Bool) (z : Bits E)
    (p : Port E h) : andBits (place g ω u w z) (.inl p) =
      if live g ω p then z p.lane else false := by
  by_cases b : live g ω p <;> simp [andBits, place, b]

omit [Fintype V] in
theorem host_load (bg : F → Sym2 (Site V E h)) (ω : V → Word h)
    (u : F → Bool) (w : Port E h → Bool) (z : Bits E) (y : Site V E h) :
    parityOn (incidence (host g bg) y) (andBits (place g ω u w z)) =
    (∑ e : E × Bool, (delta y (anchor ω (g e.1).out.1) * z e +
                     delta y (anchor ω (g e.1).out.2) * z e)) +
      parityOn (incidence bg y) u := by
  classical
  rw [load_eq, load_eq, Fintype.sum_sum_type]
  congr 1
  · rw [← Equiv.sum_comp (ports E h), Fintype.sum_prod_type]
    have aux (a : (E × Bool) × Fin (h + 1)) :
        (∑ s : Word h, edgeVal y (host g bg (.inl (ports E h (a, s))))
          (andBits (place g ω u w z) (.inl (ports E h (a, s))))) =
        edgeVal y (route g (ports E h (a, label g ω a.1.1 a.2))) (z a.1) := by
      rw [sum_eq_single (label g ω a.1.1 a.2)]
      · rw [at_port, ite_eq_left (show live g ω (ports E h (a, label g ω a.1.1 a.2)) from rfl)]
        rfl
      · intro s _ ne
        rw [at_port, ite_eq_right (show ¬ live g ω (ports E h (a, s)) from Ne.symm ne)]
        simp [edgeVal]
      · simp
    simp_rw [aux]
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun e _ => telescope g ω e y (z e)
  · refine sum_congr rfl fun e _ => ?_
    simp [andBits, place, host]

/-- A two-atom relaxation of the input rules, local to one vertex. -/
@[expose] public def input {A : Type} (G : E → Sym2 V) (r : V)
    (value : A → Bits E → ℝ) (L : Finset A) :=
  L.card ≤ 2 ∧ ∃ v, ∀ x, parityOn (incidence G v) (andBits x) = decide (v = r) →
    ∃ a ∈ L, 0 ≤ value a x

omit [Fintype V] in
theorem transfer_input {A : Type} (bg : F → Sym2 (Site V E h))
    (ω : V → Word h) (u : F → Bool) (w : Port E h → Bool) (r : Site V E h) (v₀ : V)
    (hu : ∀ y, parityOn (incidence bg y) u = (delta y r ^^ delta y (anchor ω v₀)))
    (val : A → Bits (Port E h ⊕ F) → ℝ) (L : Finset A)
    (hyp : input (host g bg) r val L) :
    L.card ≤ 2 ∧ ∃ v, ∀ z t, Defect (twins g) (fun v => delta v v₀) z t →
      t ≠ v → ∃ a ∈ L, 0 ≤ val a (place g ω u w z) := by
  obtain ⟨len, y, good⟩ := hyp
  refine ⟨len, ?_⟩
  by_cases q : ∃ v, y = anchor ω v
  · obtain ⟨v, rfl⟩ := q
    refine ⟨v, fun z t hz ne => good _ ?_⟩
    rw [host_load, hu]
    simp only [anchor_eq]
    have hl := hz v
    rw [load_eq] at hl
    have e : ∀ i : E × Bool, edgeVal v (twins g i) (z i) =
        delta v (g i.1).out.1 * z i + delta v (g i.1).out.2 * z i := by
      intro i
      unfold twins
      nth_rw 1 [← Sym2.mk_fst_out_snd_out (g i.1)]
      exact edgeVal_mk ..
    simp_rw [e] at hl
    rw [hl, decide_eq_false ne.symm, Bool.false_xor, Bool.add_eq_xor]
    simp [delta, Bool.xor_comm]
  · refine ⟨v₀, fun z _ _ _ => good _ ?_⟩
    push Not at q
    rw [host_load, hu]
    have no (v : V) : delta y (anchor ω v) = 0 := by simp [delta, q]; rfl
    simp only [no, zero_mul, add_zero, sum_const_zero, zero_add]
    exact Bool.xor_false _

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

variable {V E F A : Type} {h : ℕ}

/-- Real affine scores for a finite collection of disjuncts. -/
public structure Scores (F A : Type) where
  /-- Linear terms on the two physical bits of each edge. -/
  coeff : A → F × Bool → ℝ
  /-- Constant term in the slack. -/
  const : A → ℝ

namespace Scores

/-- Value of the affine score on the raw bits. -/
@[expose] public def val [Fintype F] (P : Scores F A) (a : A) (x : Bits F) : ℝ :=
  P.const a + ∑ i, P.coeff a i * (x i).toNat

/-- Count a support only once per dictionary entry. -/
@[expose] public def wires [Fintype F] [Fintype A] (P : Scores F A) : ℕ :=
  ∑ a, (ltfSupport (P.coeff a)).card

variable (g : E → Sym2 V) (P : Scores (Port E h ⊕ F) A)

def wire (a : A) (p : Port E h) := P.coeff a (.inl p, false)

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
lemma wires_le [Fintype A] : (∑ a, (ltfSupport (P.wire a)).card) ≤ P.wires := by
  apply sum_le_sum
  intro a _
  exact card_le_card_of_injOn (fun p => (.inl p, false))
    (fun p hp => (mem_ltfSupport ..).mpr ((mem_ltfSupport (P.wire a) p).mp hp))
    (fun _ _ _ _ he => Sum.inl.inj (congrArg Prod.fst he))

open Classical in
def offset (u : F → Bool) (a : A) (ω : V → Word h) :=
  -(P.const a +
    (∑ p, P.coeff a (.inl p, true) * (decide (live g ω p)).toNat) +
    ∑ f, (P.coeff a (.inr f, true) * (true.toNat : ℝ) + P.coeff a (.inr f, false) * (u f).toNat))

open Classical in
omit [Fintype V] [DecidableEq V] [DecidableEq E] in
lemma expand (u : F → Bool) (a : A) (ω : V → Word h) (w : Port E h → Bool) (z : Bits E) :
    P.val a (place g ω u w z) = -(P.offset g u a ω) +
      ∑ p, P.wire a p * (if live g ω p then z p.lane else w p).toNat := by
  unfold val offset
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_bool, place, sum_add_distrib, neg_neg, wire]
  ring

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem affine (u : F → Bool) (a : A) (ω : V → Word h) (w : Port E h → Bool) :
    Affine (fun z => P.val a (place g ω u w z)) := by
  classical
  refine ⟨-P.offset g u a ω + ∑ p, if live g ω p then 0 else P.wire a p * (w p).toNat,
    fun j => ∑ p, if j=p.lane ∧ live g ω p then P.wire a p else 0, fun z => ?_⟩
  dsimp only
  rw [P.expand, add_assoc]
  congr 1
  simp_rw [sum_mul]
  rw [sum_comm (s := (univ : Finset (E × Bool))),←sum_add_distrib]
  apply sum_congr rfl
  intro p _
  by_cases hp : live g ω p
  · simp [hp, ite_mul]
  · simp [hp]

def far (a : A) (ω : V → Word h) : Prop :=
  ∀ i : E, ∃ p ∈ ltfSupport (P.wire a), live g ω p ∧ p.lane.1 ∉ patch g i

open Classical in
omit [Fintype F] in
theorem frequency (a : A) (i : Port E h) :
    (#{ω : V → Word h | P.far g a ω ∧ i ∈ living g ω} : ℝ) ≤
      Real.sqrt (#(ltfSupport (P.wire a)) : ℝ) * (2 ^ h : ℝ)⁻¹ *
        Real.sqrt ((2 ^ h : ℝ)⁻¹) * Fintype.card (V → Word h) := by
  refine card_filter_le_of_live_witness (living g) (ltfSupport (P.wire a)) (P.far g a)
    (witness g i) i (by simpa [living] using single g i) (fun q _ => joint g i q) ?_
  intro ω bad hp
  obtain ⟨q, hq, l, dis⟩ := bad i.lane.1
  exact ⟨q, hq, dis, (mem_filter.mp hp).2, l⟩

theorem locate [Nonempty E] (u : F → Bool) (a : A) (ω : V → Word h) (w : Port E h → Bool)
    (simple : P.far g a ω → ForcedToConst (ltfEval (P.wire a) (P.offset g u a ω))
      (living g ω) w) :
    ∃ i, ∀ x y, read g i x = read g i y → 0 ≤ P.val a (place g ω u w x) →
      0 ≤ P.val a (place g ω u w y) := by
  classical
  by_cases b : P.far g a ω
  · obtain ⟨c, hc⟩ := simple b
    have eq (z : Bits E) :
        decide (0 ≤ P.val a (place g ω u w z)) = c := by
      have hh := hc (fun p => z p.lane)
      simpa only [expand, neg_add_eq_sub, sub_nonneg, ltfEval, restrictUpdate, living,
        mem_filter, mem_univ,
        true_and] using hh
    refine ⟨Classical.arbitrary E, fun x y _ px => of_decide_eq_true ?_⟩
    rw [eq y,←eq x]
    exact decide_eq_true px
  unfold far at b
  push Not at b
  obtain ⟨i, hi⟩ := b
  refine ⟨i, fun x y eq => ?_⟩
  suffices hh : P.val a (place g ω u w x) = P.val a (place g ω u w y) by rw [hh]; exact id
  rw [expand, expand]
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases hn : P.wire a p = 0
  · simp [hn]
  by_cases hp : live g ω p
  · simp only [ite_eq_left hp, (read_iff _).mp eq p.lane (hi p ((mem_ltfSupport ..).mpr hn) hp)]
  · simp [hp]

end Scores
end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin
variable {V E F A : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]
  [DecidableEq A] {g : E → Sym2 V} {h : ℕ}

/-- Only the scores enter the definition of the linear combination rule. -/
@[expose] public def Scores.proof (P : Scores F A) : Tests A (Bits F) :=
  ⟨P.val, fun _ => True, fun _ _ => True⟩

/-- A relaxation permitting every axiom of at most two atoms implied by
one vertex, and arbitrary nonnegative real weights. -/
@[expose] public def Refutes (G : F → Sym2 V) (r : V) (P : Scores F A) (D : ℕ → Finset A) (n : ℕ) :=
  P.proof.Valid (input G r P.val) D n ∧ ∃ i < n, D i = ∅

theorem Tests.Valid.project {X Y : Type} {T : Tests A X} {U : Tests A Y}
    {init : Finset A → Prop} {D : ℕ → Finset A} {n : ℕ}
    (valid : T.Valid init D n) (p : Y → X) (eq : ∀ a y, U.score a y = T.score a (p y)) :
    U.Valid init D n := by
  intro i hi
  rcases valid i hi with ax | ⟨j, hj, h⟩ | ⟨b, hb, s, u, a, w, side, he⟩
  · exact .inl ax
  · refine .inr (.inl ⟨j, hj, ?_⟩)
    rcases h with sub|⟨a, ma, neg⟩
    · exact .inl sub
    · exact .inr ⟨a, ma, fun y => by rw [eq]; exact neg _⟩
  · exact .inr (.inr ⟨b, hb, s, u, a, w, side, fun y => by simp only [eq, he]⟩)

theorem need [Nonempty E]
    {bg : F → Sym2 (Site V E h)} (r : Site V E h) (s : V)
    (P : Scores (Port E h ⊕ F) A)
    {k d b K t n : ℕ} (room : Model.Room g k) (hg : (toSimpleGraph g).Connected)
    (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ d)
    (budget : Fintype.card E * 2 ^ (4 * d) ≤ K * b)
    (bound : K * t + 2 * b + 2 ≤ k)
    {D : ℕ → Finset A} (valid : Refutes (host g bg) r P D n)
    (short : n < 2 ^ t)
    (ω : V → Word h) (u : F → Bool)
    (hu : ∀ y, parityOn (incidence bg y) u = (delta y r ^^ delta y (anchor ω s)))
    (w : Port E h → Bool) :
    ∃ a, P.far g a ω ∧ ¬ ForcedToConst (ltfEval (P.wire a) (P.offset g u a ω))
      (living g ω) w := by
  by_contra! simple
  choose loc hl using fun a => P.locate g u a ω w (simple a)
  let M : Model g (fun v => delta v s) A :=
    ⟨loc, fun a z => P.val a (place g ω u w z), fun a => P.affine g u a ω w, hl⟩
  have odd : parityOn univ (fun v => delta v s) = true := by
    simp [delta, parityOn, filter_eq']
  apply short.not_ge
  refine M.local_lower room hg odd deg budget bound
    (input := input (host g bg) r P.val)
    (fun L hL => transfer_input g bg ω u w r s hu P.val L hL) ?_ valid.2
  intro T eq
  exact valid.1.project (place g ω u w) (fun a z => by rw [eq]; rfl)

theorem host_bound [Fintype A] [Nonempty V] [Nonempty E]
    {bg : F → Sym2 (Site V E h)} (r : Site V E h)
    (P : Scores (Port E h ⊕ F) A)
    {k d b K t n : ℕ} (room : Model.Room g k) (hg : (toSimpleGraph g).Connected)
    (conn : (toSimpleGraph bg).Connected)
    (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ d)
    (budget : Fintype.card E * 2 ^ (4 * d) ≤ K * b)
    (bound : K * t + 2 * b + 2 ≤ k)
    {D : ℕ → Finset A} (valid : Refutes (host g bg) r P D n)
    (short : n < 2 ^ t) :
    1 ≤ 8 * (2 ^ h : ℝ)⁻¹ * Real.sqrt ((2 ^ h : ℝ)⁻¹) * P.wires := by
  classical
  let s := Classical.arbitrary V
  choose u hu using fun ω : V → Word h =>
    Tseitin.exists_forall_parityOn_incidence_eq_xor conn r (anchor ω s)
  have pay := wire_budget P.wire (fun a ω => P.offset g (u ω) a ω) (living g)
    univ (by rw [card_univ]; omega) (P.far g) (p := (2 ^ h : ℝ)⁻¹)
    (fun a i _ => P.frequency g a i) (fun ω _ w =>
      need r s P room hg deg budget bound valid short ω (u ω) (hu ω) w)
  exact pay.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast P.wires_le) (by positivity))

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin
variable {V E F : Type} {h : ℕ} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]

open Classical in
omit [Fintype V] [DecidableEq E] in
theorem route_degree (g : E → Sym2 V)
    (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ 120)
    (y : Site V E h) :
    (univ.filter fun p : Port E h => y ∈ route g p).card ≤ 480 := by
  rcases y with ⟨v, x⟩
  cases v with
  | inl v =>
    let S := (univ.filter fun e => v ∈ g e) ×ˢ (univ : Finset Bool)
    let T := S ×ˢ (univ : Finset Bool)
    let f : (E × Bool) × Bool → Port E h :=
      fun z => ⟨z.1, if z.2 then 0 else Fin.last h, x⟩
    have small : T.card ≤ 480 := by
      simp only [T, S, card_product, card_univ, Fintype.card_bool]
      have := deg v
      omega
    refine le_trans (card_le_card ?_) (le_trans (card_image_le (f := f)) small)
    rintro ⟨e, i, w⟩ hp
    rcases Sym2.mem_iff.mp (mem_filter.mp hp).2 with hl|hr
    · change (Sum.inl v, x) = left g e w i at hl
      cases i using Fin.cases with
      | zero =>
        simp only [left, Fin.cases_zero, Prod.mk.injEq, Sum.inl.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        refine mem_image.mpr ⟨(e, true), ?_, rfl⟩
        simp only [T, S, mem_product, mem_univ, and_true, mem_filter, true_and]
        exact Sym2.out_fst_mem _
      | succ i => simp [left] at hl
    · change (Sum.inl v, x) = right g e w i at hr
      cases i using Fin.lastCases with
      | last =>
        simp only [right, Fin.lastCases_last, Prod.mk.injEq, Sum.inl.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        refine mem_image.mpr ⟨(e, false), ?_, rfl⟩
        simp only [T, S, mem_product, mem_univ, and_true, mem_filter, true_and]
        exact Sym2.out_snd_mem _
      | cast j => simp [right] at hr
  | inr v =>
    obtain ⟨e, j⟩ := v
    let f : Bool × Bool → Port E h :=
      fun z => ⟨e, if z.1 then j.succ else j.castSucc, Function.update x j z.2⟩
    refine le_trans (card_le_card ?_) (le_trans (card_image_le
      (s := (univ : Finset (Bool × Bool))) (f := f)) (by simp))
    rintro ⟨e', i, w⟩ hp
    rcases Sym2.mem_iff.mp (mem_filter.mp hp).2 with hl|hr
    · change (Sum.inr (e, j), x) = left g e' w i at hl
      cases i using Fin.cases with
      | zero => simp [left] at hl
      | succ i =>
        simp only [left, Fin.cases_succ, Prod.mk.injEq, Sum.inr.injEq] at hl
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hl
        exact mem_image.mpr ⟨(true, w j), mem_univ _, by simp [f]⟩
    · change (Sum.inr (e, j), x) = right g e' w i at hr
      cases i using Fin.lastCases with
      | last => simp [right] at hr
      | cast i =>
        simp only [right, Fin.lastCases_castSucc, Prod.mk.injEq, Sum.inr.injEq] at hr
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hr
        exact mem_image.mpr ⟨(false, w j), mem_univ _, by simp [f]⟩

/-- At least one crossing edge per 6000 vertices on the smaller side of each cut. -/
@[expose] public def Expands (G : F → Sym2 V) : Prop :=
  ∀ S : Finset V, 2 * S.card ≤ Fintype.card V → S.card ≤ 6000 * (edgeCut G S).card

omit [Fintype V] in
theorem host_degree (g : E → Sym2 V) (bg : F → Sym2 (Site V E h))
    (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ 120)
    (bgdeg : ∀ v, (incidence bg v).card ≤ 120) (y : Site V E h) :
    (incidence (host g bg) y).card ≤ 600 := by
  classical
  let R := univ.filter (fun p : Port E h => y ∈ route g p)
  have sub : incidence (host g bg) y ⊆ R.disjSum (incidence bg y) := by
    rintro (p|e) h
    · exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _, (mem_incidence.mp h).1⟩)
    · have h' := mem_incidence.mp h
      exact inr_mem_disjSum.mpr (mem_incidence.mpr h')
  refine (card_le_card sub).trans ?_
  rw [card_disjSum]
  exact Nat.add_le_add (route_degree g deg y) (bgdeg y)

theorem host_expands (g : E → Sym2 V) (bg : F → Sym2 (Site V E h))
    (he : Expands bg) : Expands (host g bg) := by
  intro S hs
  refine (he S hs).trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn Sum.inr
  · intro e h
    obtain ⟨v, hv, w, hw, eq⟩ := mem_edgeCut.mp h
    exact mem_edgeCut.mpr ⟨v, hv, w, hw, eq⟩
  · exact fun _ _ _ _ eq => Sum.inr.inj eq

/-- Connectivity, edge expansion and balanced-cut size for the fixed expander. -/
public theorem expander_data [Nontrivial V] :
    let G := RotationMap.expander V
    (toSimpleGraph G.edgeEnds).Connected ∧ Expands G.edgeEnds ∧
    (Fintype.card V : ℕ∞) ≤ 18000 * minBalancedCut G.edgeEnds := by
  let G := RotationMap.expander V
  have hh : 1 / 6000 ≤ G.edgeExpansion := RotationMap.le_edgeExpansion_expander V
  refine ⟨by rw [RotationMap.toSimpleGraph_edgeEnds]
             exact G.connected_toSimpleGraph_of_edgeExpansion_pos (by linarith), ?_, ?_⟩
  · intro S hs
    rw [G.card_edgeCut_edgeEnds]
    exact_mod_cast (show (S.card : ℝ) ≤ 6000 * (G.interedges S Sᶜ).card by
      nlinarith [G.edgeExpansion_mul_card_le hs, Nat.cast_nonneg (α := ℝ) S.card])
  · exact RotationMap.card_le_minBalancedCut_expander V

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

/-- All input lines here have at most two atoms. In particular this counts a reusable
dictionary only once even if a proof line has unbounded fan-out. -/
@[expose] public def Hard {V F : Type} [DecidableEq V] [Fintype F] (G : F → Sym2 V) (r : ℕ) :=
  ∀ (root : V) {A : Type} [Fintype A] [DecidableEq A] (P : Scores F A)
    (D : ℕ → Finset A) (n : ℕ), Refutes G root P D n → 2 ^ (3 * r) ≤ 8 * (n + P.wires)

private theorem convert_cost (r w : ℕ)
    (h : 1 ≤ 8 * (2 ^ (2 * r) : ℝ)⁻¹ * Real.sqrt ((2 ^ (2 * r) : ℝ)⁻¹) * w) :
    2 ^ (3 * r) ≤ 8 * w := by
  rw [Nat.mul_comm 2 r, pow_mul, Real.sqrt_inv, Real.sqrt_sq (by positivity)] at h
  have t : (2:ℝ) ^ (3 * r) ≤ 8 * w := by
    rw [Nat.mul_comm 3 r, pow_mul]
    field_simp at h
    linarith
  exact_mod_cast t

private def scale : ℕ := 4 * (2 * 120) * 18000
private def rate : ℕ := 120 * scale * 2 ^ (4 * 120)
def slots (r : ℕ) := rate * (3 * r) + 2
def base (r : ℕ) := scale * slots r
/-- The constant translating the routing parameter into vertex count. -/
public def factor : ℕ := scale * (rate * 3 + 2) * 481

variable {V E F : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]

lemma target_room {r : ℕ} (size : Fintype.card V = base r) (g : E → Sym2 V)
    (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ 120)
    (ex : (Fintype.card V : ℕ∞) ≤ 18000 * minBalancedCut g) :
    Model.Room g (3 * slots r) := by
  have b : 0 < slots r := by unfold slots; omega
  have big : 2 ≤ Fintype.card V := by rw [size, base, scale]; omega
  apply room_of_cut big deg
  by_contra! h
  have cmp := ex.trans (mul_le_mul_right h 18000)
  have hn : Fintype.card V ≤ 18000 * (3 * slots r * (2 * 120)) := by exact_mod_cast cmp
  rw [size, base, scale] at hn
  omega

-- Normalizing the finite neighborhood count evaluates 2^480.
set_option exponentiation.threshold 1024 in
theorem stage {r : ℕ} [Nonempty V] [Nonempty E]
    (size : Fintype.card V = base r) (edges : Fintype.card E ≤ Fintype.card V * 120)
    (g : E → Sym2 V) (bg : F → Sym2 (Site V E (2 * r)))
    (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ 120)
    (ex : (Fintype.card V : ℕ∞) ≤ 18000 * minBalancedCut g)
    (hg : (toSimpleGraph g).Connected) (conn : (toSimpleGraph bg).Connected) :
    Hard (host g bg) r := by
  intro u A _ _ P D n valid
  by_cases short : n < 2 ^ (3 * r)
  · have budget : Fintype.card E * 2 ^ (4 * 120) ≤ rate * slots r := by
      refine (Nat.mul_le_mul_right _ edges).trans_eq ?_
      rw [size, base, rate]
      ac_rfl
    have cap : rate * (3 * r) + 2 * slots r + 2 ≤ 3 * slots r := by unfold slots; omega
    have bound := host_bound u P (target_room size g deg ex) hg conn deg
      budget cap valid short
    exact (convert_cost _ _ bound).trans (by omega)
  · omega

omit [DecidableEq V] [DecidableEq E] in
lemma site_bounds {r : ℕ} (hr : 0 < r)
    (size : Fintype.card V = base r) (edges : Fintype.card E ≤ Fintype.card V * 120) :
    2 ^ (2 * r) ≤ Fintype.card (Site V E (2 * r)) ∧
    Fintype.card (Site V E (2 * r)) ≤ factor * r ^ 2 * 2 ^ (2 * r) ∧
    Fintype.card (Port E (2 * r)) ≤ 2 * Fintype.card (Site V E (2 * r)) := by
  have pos : 0 < Fintype.card V := by rw [size, base, scale, slots]; positivity
  have lim : Fintype.card V ≤ scale * (rate * 3 + 2)*r := by
    rw [size, base, slots, mul_assoc]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  rw [← Fintype.card_congr (ports E (2 * r))]
  simp only [Site, Word, Fintype.card_prod, Fintype.card_sum, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity), Nat.mul_le_mul_right _ ?_, ?_⟩
  · have grow := Nat.mul_le_mul_right r edges
    have v := Nat.le_mul_of_pos_right (Fintype.card V) hr
    have main := Nat.mul_le_mul_right r lim
    unfold factor
    nlinarith only [grow, v, main]
  · rw [←mul_assoc]
    apply Nat.mul_le_mul_right
    nlinarith [Nat.le_mul_of_pos_right (Fintype.card E) hr]

end Cslib.Logic.PL.ResLP.Tseitin

namespace Cslib.Logic.PL.ResLP.Tseitin

/-- Certificate of a lower bound with at most a constant number of edges per vertex. -/
@[expose] public def FamilyAt (r : ℕ) (V F : Type) [Fintype V] [DecidableEq V] [Fintype F]
    (G : F → Sym2 V) : Prop :=
  2 ^ (2 * r) ≤ Fintype.card V ∧ Fintype.card V ≤ factor * r ^ 2 * 2 ^ (2 * r) ∧
  Fintype.card F ≤ 122 * Fintype.card V ∧
  (∀ v, (incidence G v).card ≤ 600) ∧ (toSimpleGraph G).Connected ∧ Expands G ∧ Hard G r

variable {V E F : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype F] in
lemma host_connected {h : ℕ} (g : E → Sym2 V) (bg : F → Sym2 (Site V E h))
    (conn : (toSimpleGraph bg).Connected) : (toSimpleGraph (host g bg)).Connected := by
  apply conn.mono
  intro u v euv
  obtain ⟨ne, e, h⟩ := toSimpleGraph_adj.mp euv
  exact toSimpleGraph_adj.mpr ⟨ne, Sum.inr e, h⟩

private theorem assembly [Nonempty V] [Nonempty E]
    {r : ℕ} (hr : 0 < r)
    (size : Fintype.card V = base r) (edges : Fintype.card E ≤ Fintype.card V * 120)
    (g : E → Sym2 V) (bg : F → Sym2 (Site V E (2 * r)))
    (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ 120)
    (ex : (Fintype.card V : ℕ∞) ≤ 18000 * minBalancedCut g)
    (hg : (toSimpleGraph g).Connected) (conn : (toSimpleGraph bg).Connected)
    (exp : Expands bg) (num : Fintype.card F ≤ Fintype.card (Site V E (2 * r)) * 120)
    (bgdeg : ∀ v, (incidence bg v).card ≤ 120) :
    FamilyAt r _ _ (host g bg) := by
  obtain ⟨lo, hi, ports⟩ := site_bounds hr size edges
  refine ⟨lo, hi, ?_, host_degree g bg deg bgdeg, host_connected g bg conn,
    host_expands g bg exp, stage size edges g bg deg ex hg conn⟩
  rw [Fintype.card_sum]
  omega

private theorem assemble_base [Nonempty V] [Nonempty E]
    {r : ℕ} (hr : 0 < r)
    (size : Fintype.card V = base r) (edges : Fintype.card E ≤ Fintype.card V * 120)
    (g : E → Sym2 V) (deg : ∀ v, (univ.filter fun e => v ∈ g e).card ≤ 120)
    (ex : (Fintype.card V : ℕ∞) ≤ 18000 * minBalancedCut g)
    (hg : (toSimpleGraph g).Connected) :
    FamilyAt r _ _ (host g (RotationMap.expander (Site V E (2 * r))).edgeEnds) := by
  let G := RotationMap.expander (Site V E (2 * r))
  have : Nontrivial (Site V E (2 * r)) := by
    apply Fintype.one_lt_card_iff_nontrivial.mp
    exact lt_of_lt_of_le (one_lt_pow₀ (by decide) (by omega)) (site_bounds hr size edges).1
  obtain ⟨conn, exp, _⟩ := expander_data (V := Site V E (2 * r))
  refine assembly hr size edges g G.edgeEnds deg ex hg conn exp ?_ ?_
  · simpa only [Fintype.card_coe, Fintype.card_fin] using G.card_edges_le
  · intro v
    simpa only [Fintype.card_fin] using G.card_incidence_edgeEnds_le v

/-- There are arbitrarily large bounded-degree expander instances.
All choices of a single charged vertex have the stated lower bound. -/
public theorem family (r : ℕ) (hr : 0 < r) :
    ∃ (U B : Type) (fv : Fintype U) (dv : DecidableEq U) (fe : Fintype B)
      (G : B → Sym2 U), @FamilyAt r U B fv dv fe G := by
  have pos : 1 < base r := by unfold base scale slots; omega
  generalize he : base r = q at pos
  let G := RotationMap.expander (Fin q)
  have : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr pos
  have : Nonempty ↥G.edges :=
    ⟨⟨_, G.mk_mem_edges (⟨0, Nat.zero_lt_of_lt pos⟩, 0)⟩⟩
  obtain ⟨hg, _, ex⟩ := expander_data (V := Fin q)
  have e : Fintype.card ↥G.edges ≤ Fintype.card (Fin q) * 120 :=
    by simpa only [Fintype.card_coe, Fintype.card_fin] using G.card_edges_le
  have main := assemble_base hr ((Fintype.card_fin _).trans he.symm) e G.edgeEnds
    (fun v => by simpa using G.card_edgesAt_le v) ex hg
  exact ⟨_, _, _, _, _, _, main⟩

end Cslib.Logic.PL.ResLP.Tseitin
