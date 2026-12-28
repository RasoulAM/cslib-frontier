/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.CappedDescentRep
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CappedDescentTour

/-!
# The positions of the candidates of the capped descent

The position of a candidate (`PositionDescent.candPos`) is the cursor at the first stop of the run
from its node. In a solved descent the run from the node of an old entry `j` stops first at the
value of the number `j` after the group, and the run from the node of a term at its endpoint
(`PositionDescent.stop_walk`, `PositionDescent.stop_chosen`). In the capped descent these are the
candidates of the candidate row (`CandidateRow.cand`), so the representative test of the route of
the capped descent is the representative test of the positions of the candidates.

## Main results

* `PositionDescent.candPos_eq_val`: the position of a candidate in a solved descent.
* `capDescent_candPos`: the positions of the candidates of the capped descent are the candidates
  of its candidate row.
* `capDescent_isRep_iff`: so the representative tests agree.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram.WithCalls.Tour Cslib.RowCompression

namespace PositionDescent

variable {ρ : Type} {D : PositionDescent ρ ℕ} {root : ρ}

/-- A node that is no pop onto at most `m` records is no stop. -/
private theorem stopAt_eq_false {m : ℕ} {k : Node}
    (h : ∀ rs' ℓ n, k = .pop rs' ℓ n → m < rs'.length) : stopAt m k = false := by
  cases k with
  | pop rs' ℓ n => simpa [stopAt] using (h rs' ℓ n rfl).ne'
  | _ => rfl

/-- The position of a candidate is the cursor at the first pop onto the records `rs` of the run
from its node, if all earlier pops are onto more records, and there is none if all pops are. -/
private theorem candPos_eq_of_stop {x : ℕ} {rs : List Record} {ℓ N j : ℕ} {k : Node}
    {v : Option ℕ} (hk : candNode rs ℓ (candCode N j) = k)
    (h1 : ∀ y, v = some y → ∃ n ℓ' k', (D.tour root).stepN n (x, k) = some (y, .pop rs ℓ' k') ∧
      ∀ i < n, ∀ z, (D.tour root).stepN i (x, k) = some z →
        ∀ rs' ℓ'' k'', z.2 = .pop rs' ℓ'' k'' → rs.length < rs'.length)
    (h2 : v = none → ∀ i z, (D.tour root).stepN i (x, k) = some z →
      ∀ rs' ℓ'' k'', z.2 = .pop rs' ℓ'' k'' → rs.length < rs'.length) :
    D.candPos root x rs ℓ N j = v := by
  subst hk
  rcases v with _ | y
  · by_contra hp
    obtain ⟨n, z, hn, hs⟩ := candPos_ne_none.mp hp
    rw [stopAt_eq_false (h2 rfl n z hn)] at hs
    exact Bool.false_ne_true hs
  · obtain ⟨n, ℓ', k', hn, hd⟩ := h1 y rfl
    exact candPos_eq hn (by simp [stopAt]) fun i hi z hz => stopAt_eq_false (hd i hi z hz)

variable {val : ρ → ℕ → ℕ → ℕ → Option ℕ} {rank : ρ → ℕ}

/-- **The position of a candidate in a solved descent**: an old entry `j < N` has the value of the
number `j` after the group, and the term `j - N` its endpoint. -/
theorem candPos_eq_val (hs : D.Solves root val)
    (hrank : ∀ {c c' : ρ} {ℓ e q : ℕ} {l : DescentLine ρ ℕ}, D.line c ℓ e = some l →
      l.child = some (c', q) → rank c' < rank c)
    (hroute : ∀ {c : ρ} {x : ℕ} {ℓ o o' : ℕ}, D.route c x ℓ o = some (.inl o') →
      ℓ + 1 < D.groups c)
    {rs : List Record} {c : ρ} (hrow : D.row root rs = some c) (x ℓ N j : ℕ) :
    D.candPos root x rs ℓ N j =
      if j < N then val c x (ℓ + 1) j else D.termVal val c ℓ (j - N) x := by
  by_cases hj : j < N
  · have hn : candNode rs ℓ (candCode N j) = .walk rs (ℓ + 1) j := by
      simp [candNode, candCode_eq, hj, show (2 * j + 1) % 2 = 1 by omega,
        show (2 * j + 1) / 2 = j by omega]
    have h := stop_walk hs hrank hroute hrow x (ℓ + 1) j
    simp only [hj, ↓reduceIte]
    exact candPos_eq_of_stop hn h.1 h.2
  · have hn : candNode rs ℓ (candCode N j) = .chosen rs ℓ (j - N) := by
      simp [candNode, candCode_eq, hj]
    have h := stop_chosen hs hrank hroute hrow x ℓ (j - N)
    simp only [hj, ↓reduceIte]
    refine candPos_eq_of_stop hn (fun y hy => ?_) h.2
    obtain ⟨n, k, hn', hd⟩ := h.1 y hy
    exact ⟨n, ℓ, k, hn', hd⟩

end PositionDescent

open PositionDescent Cslib.LogSpaceDerandomization.FourthRootHierarchyParams NormalizedMoments
open Turing.CounterProgram.WithCalls

variable {P : ℕ} [Fact P.Prime] {read : DescriptorRead concreteParams.m} {p : EstimatorParams}
  {N ζBits ηBits c margin precision K : ℕ} {base : Move ℕ}
  {low : RowCallData concreteParams.m → Move ℕ} {M₀ tokens : ℕ} {admits : ℕ → ℕ → Bool}
  {ports : ℕ}
  (hfix : ∀ q, read.position q = cappedPositionRead P read p N ζBits ηBits c margin precision K q)
  (hbase : ∀ x q, read.basePort x q = (base.up q x).map Prod.snd)
  (hlow : ∀ r : RowCallData concreteParams.m, r.clock < M₀ → r.task.kind.isCorrection = true →
    ∀ x < P, read.position r x = ((low r).up r.port x).map Prod.snd)
  (hbaseV : base.Valid tokens (· < P)) (hN : N ≤ tokens)

include hfix hbase hlow hbaseV hN in
/-- **The positions of the candidates of the capped descent** are the candidates of the candidate
row of the row `r` of the records `rs`, for a candidate `j` of the group with code `ℓ` at a
cursor `x` below `P`, from a root of budget at most `M₀`. -/
theorem capDescent_candPos {root : DescentRow P} (hroot : root.budget ≤ M₀)
    {rs : List Record} {r : DescentRow P}
    (hrow : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits ports).row root rs =
      some r) {x ℓ j : ℕ} (hx : x < P) (hℓ : ℓ < groups r.budget)
    (hj : j < (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
      (r.group ℓ)) :
    (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits ports).candPos root x rs
        ℓ (CandidateRow.oldLen r.cap (r.group ℓ)) j =
      ((descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).cand r.cap (r.group ℓ)
        j).map ZMod.val := by
  set X := descentCandidates read p N ζBits ηBits c margin r (x : ZMod P) with hX
  have hrow' := hrow
  rw [capDescent_row] at hrow'
  have hs : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits ports).Solves
      root (descentVal read p N ζBits ηBits c margin) := ⟨fun x ℓ o h =>
    (cappedDescent_solves tokens admits hfix hbase hlow hbaseV hN hroot).eq x ℓ o
      (by rwa [capDescent_row] at h)⟩
  have hrank {w w' : DescentRow P} {ℓ e q : ℕ} {l : DescentLine (DescentRow P) ℕ}
      (hl : descentLine p N base low M₀ w ℓ e = some l) (hc : l.child = some (w', q)) :
      w'.budget < w.budget :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (w.slack_pos ℓ)) (descentLine_child base low M₀ hl hc).1
  rw [candPos_eq_val hs hrank (cappedDescent_route_inl base low M₀ tokens admits · |>.1) hrow,
    CandidateRow.cand_eq_split]
  by_cases ho : j < CandidateRow.oldLen r.cap (r.group ℓ)
  · have hj' : groups r.budget - (ℓ + 1) = r.group ℓ := by
      unfold DescentRow.group
      omega
    have hsp : CandidateRow.split r.cap (r.group ℓ) j = .inl j :=
      CandidateRow.split_eq_iff.mpr ⟨rfl, fun c' h => Sum.inl.inj h ▸ ho⟩
    rw [hsp]
    simp [ho, descentVal, hx, hj', hX]
  have hsp : CandidateRow.split r.cap (r.group ℓ) j =
      .inr (j - CandidateRow.oldLen r.cap (r.group ℓ)) :=
    CandidateRow.split_eq_iff.mpr ⟨(Nat.add_sub_cancel' (Nat.le_of_not_lt ho)).symm, by simp⟩
  have : NeZero N := ⟨fun h0 => by
    simp only [CandidateRow.count_eq, hX, descentCandidates_terms, h0, descCount, mul_zero,
      zero_mul] at hj
    omega⟩
  have hM := cappedDescent_row_budget_le base low M₀ tokens admits hroot hrow'
  have ht : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits ports).termVal
      (descentVal read p N ζBits ηBits c margin) r ℓ (j - CandidateRow.oldLen r.cap (r.group ℓ)) x =
    (cappedDescent read p N ζBits ηBits c margin base low M₀ tokens admits).termVal
      (descentVal read p N ζBits ηBits c margin) r ℓ (j - CandidateRow.oldLen r.cap (r.group ℓ))
        x := rfl
  simp only [ho, ↓reduceIte, hsp, Sum.elim_inr, hX, descentCandidates_term,
    ZMod.val_natCast_of_lt hx]
  rw [ht, ← encodedEndpoint_eq_termVal tokens admits hfix hbase hlow r hM hℓ hx, Option.map_map]
  rcases h : (Desc.ofNat concreteParams.m N (r.slack ℓ) (j - CandidateRow.oldLen r.cap
    (r.group ℓ))).encodedEndpoint read.basePort p (.ofTask r.task) concreteParams.k N r.budget
      (r.slack ℓ) P (ofEnv r.env) read.position x with _ | y
  · rfl
  have hy : y < P := Desc.encodedEndpoint_lt
    (fun q y hq h => by
      rw [hbase] at h
      obtain ⟨⟨t, y'⟩, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      exact (hbaseV.up_eq (by omega) hx hu).2.1)
    (fun _ _ _ h => cappedPositionRead_lt (by rwa [← hfix])) h
  simp [ZMod.val_natCast_of_lt hy]

/-- The representative test is kept by an injective map of the positions up to the candidate. -/
private theorem isRep_map_iff {ι κ : Type} {f : ℕ → Option ι} {g : ℕ → Option κ} {e : ι → κ}
    (he : Function.Injective e) {k : ℕ} (h : ∀ j ≤ k, g j = (f j).map e) :
    IsRep g k ↔ IsRep f k := by
  unfold IsRep
  refine and_congr ?_ (forall₂_congr fun c' hc' => ?_)
  · rw [h k le_rfl, ne_eq, Option.map_eq_none_iff]
  · rw [h k le_rfl, h c' hc'.le, (Option.map_injective he).ne_iff]

include hfix hbase hlow hbaseV hN in
/-- **The representative test of the route of the capped descent** is the representative test of
the positions of the candidates (`PositionDescent.candPos`) of the capped descent. -/
theorem capDescent_isRep_iff {root : DescentRow P} (hroot : root.budget ≤ M₀)
    {rs : List Record} {r : DescentRow P}
    (hrow : (capDescent read p N ζBits ηBits c margin base low M₀ tokens admits ports).row root rs =
      some r) {x ℓ k : ℕ} (hx : x < P) (hℓ : ℓ < groups r.budget)
    (hk : k < (descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).count r.cap
      (r.group ℓ)) :
    IsRep ((capDescent read p N ζBits ηBits c margin base low M₀ tokens admits ports).candPos
        root x rs ℓ (CandidateRow.oldLen r.cap (r.group ℓ))) k ↔
      IsRep ((descentCandidates read p N ζBits ηBits c margin r (x : ZMod P)).cand r.cap
        (r.group ℓ)) k :=
  isRep_map_iff (ZMod.val_injective P) fun _ hj =>
    capDescent_candPos hfix hbase hlow hbaseV hN hroot hrow hx hℓ (lt_of_le_of_lt hj hk)

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
