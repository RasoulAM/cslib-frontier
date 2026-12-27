/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.UpperCaseArcs
import Mathlib.Data.Int.Interval

/-!
# The numbers in the upper-case checker stay small

The rounds of `STNU.reductionCheck` shorten edges and lower a potential. A program on machine words
needs one bound on all these numbers.

The edges into the ends of links are lengths of paths through the other edges, so each potential of
the other edges is a potential of all. The other edges are never less than `-W`, where `W` bounds
the numbers in the network. Edges of length at least `-W` that have a potential have one with values
from `0` to `n * W`. This bounds the lengths from below. The potential of the checker is the
greatest one below the first, so it is bounded as well.

## Main results

* `STNU.exists_small_potential`: a potential with values from `0` to `n * W`.
* `STNU.Small.round`: the invariant that keeps the numbers small lasts through a round.
* `STNU.Small.natAbs_le`: the potential moves away from the first one by at most `n * W`.
* `STNU.Tracks.round`, `STNU.Tracks.natAbs_pot_le`, `STNU.Tracks.natAbs_le`: all of this together,
  for the tables that a program stores.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.STNU

open Cslib.Algorithms.ShortestPaths

variable {n m : ℕ}

/-- **A small potential.** If edges of length at least `-W` have a potential, they have one with
values from `0` to `n * W`: gaps between values can be closed to length `W`. -/
theorem exists_small_potential {arc : Fin n → Fin n → WithTop ℤ} {W : ℕ}
    (hW : ∀ {p q} {v : ℤ}, arc p q = v → -(W : ℤ) ≤ v) {h : Fin n → ℤ}
    (hh : ∀ p q, (h q : WithTop ℤ) ≤ h p + arc p q) :
    ∃ s : Fin n → ℤ, (∀ p, 0 ≤ s p ∧ s p ≤ n * W) ∧ ∀ p q, (s q : WithTop ℤ) ≤ s p + arc p q := by
  -- The numbers at most `W` below a value; `s p` counts those up to `h p`.
  let L : Finset ℤ := Finset.univ.biUnion fun u => Finset.Ioc (h u - W) (h u)
  let s (p : Fin n) : ℕ := (L.filter (· ≤ h p)).card
  have hL : L.card ≤ n * W := by
    refine Finset.card_biUnion_le.trans ?_
    simp
  refine ⟨fun p => s p, fun p => ⟨Int.natCast_nonneg _, ?_⟩, fun p q => ?_⟩
  · have : s p ≤ n * W := (Finset.card_filter_le _ _).trans hL
    dsimp only
    exact_mod_cast this
  cases e : arc p q with
  | top => simp
  | coe v =>
    have h₁ := hh p q
    rw [e] at h₁
    have h₁ : h q ≤ h p + v := by exact_mod_cast h₁
    have h₂ := hW e
    suffices (s q : ℤ) ≤ s p + v by exact_mod_cast this
    simp only [s]
    rcases le_total (h p) (h q) with hpq | hpq
    · have hsub : L.filter (· ≤ h q) ⊆ L.filter (· ≤ h p) ∪ Finset.Ioc (h p) (h q) := fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc] at ht ⊢
        by_cases h : t ≤ h p
        · exact .inl ⟨ht.1, h⟩
        · exact .inr ⟨not_le.mp h, ht.2⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Int.card_Ioc] at this
      omega
    · have hsub : L.filter (· ≤ h q) ∪ Finset.Ioc (max (h q) (h p - W)) (h p) ⊆
          L.filter (· ≤ h p) := fun t ht => by
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Ioc] at ht ⊢
        rcases ht with ht | ht
        · exact ⟨ht.1, ht.2.trans hpq⟩
        · exact ⟨Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, Finset.mem_Ioc.mpr
            ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩⟩, ht.2⟩
      have hdisj : Disjoint (L.filter (· ≤ h q)) (Finset.Ioc (max (h q) (h p - W)) (h p)) :=
        Finset.disjoint_left.mpr fun t ht ht' => by
          simp only [Finset.mem_filter, Finset.mem_Ioc] at ht ht'
          exact absurd ((le_max_left _ _).trans_lt ht'.1) (not_lt.mpr ht.2)
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Int.card_Ioc] at this
      omega

/-- The ordinary edges, but only those of the network into the ends of links. -/
@[expose] def basicEdges (N : STNU (Fin n) (Fin m) ℤ) (O : Fin n → Fin n → WithTop ℤ)
    (p q : Fin n) : WithTop ℤ :=
  if ∃ j, N.tgt j = q then N.req p q else O p q

variable {N : STNU (Fin n) (Fin m) ℤ} {O : Fin n → Fin n → WithTop ℤ} {W : ℕ} {h₀ h : Fin n → ℤ}

private theorem basicEdges_ge (hO : ∀ p q, O p q ≤ N.req p q) (p q : Fin n) :
    O p q ≤ N.basicEdges O p q := by
  unfold basicEdges
  split_ifs
  exacts [hO p q, le_rfl]

/-- What keeps the numbers of the checker small: the edges `O` and the potential `h`, when the first
potential was `h₀`. -/
structure Small (N : STNU (Fin n) (Fin m) ℤ) (W : ℕ) (h₀ : Fin n → ℤ)
    (O : Fin n → Fin n → WithTop ℤ) (h : Fin n → ℤ) : Prop where
  /-- Edges that do not lead into the end of a link are at least `-W`. -/
  neg_le {p q : Fin n} {v : ℤ} : (∀ j, N.tgt j ≠ q) → O p q = v → -(W : ℤ) ≤ v
  /-- The edges into the ends of links follow from the others. -/
  basic {s : Fin n → ℤ} : N.IsLowerPotential (N.basicEdges O) s → N.IsLowerPotential O s
  /-- The potential is at least each one below the first. -/
  greatest {s : Fin n → ℤ} : N.IsLowerPotential (N.basicEdges O) s → (∀ p, s p ≤ h₀ p) →
    ∀ p, s p ≤ h p
  /-- The potential only decreases. -/
  le (p : Fin n) : h p ≤ h₀ p

theorem small_init (hW : ∀ {p q} {v : ℤ}, N.req p q = v → -(W : ℤ) ≤ v) :
    N.Small W h₀ N.req h₀ := by
  have h : N.basicEdges N.req = N.req := by
    funext p q
    simp [basicEdges]
  exact ⟨fun _ => hW, fun hs => h ▸ hs, fun _ hs => hs, fun _ => le_rfl⟩

/-- There is a small potential of the edges. -/
theorem Small.exists_potential (hs : N.Small W h₀ O h) (hpot : N.IsLowerPotential O h)
    (hO : ∀ p q, O p q ≤ N.req p q) (hreq : ∀ {p q} {v : ℤ}, N.req p q = v → -(W : ℤ) ≤ v)
    (hlow : ∀ k, -(W : ℤ) ≤ N.lower k) : ∃ s : Fin n → ℤ, (∀ p, 0 ≤ s p ∧ s p ≤ n * W) ∧
      N.IsLowerPotential (N.basicEdges O) s := by
  obtain ⟨s, h₁, h₂⟩ := exists_small_potential (W := W)
    (arc := fun p q => min (N.basicEdges O p q) (N.lowerArc p q)) (fun {p q v} hv => by
      rcases min_choice (N.basicEdges O p q) (N.lowerArc p q) with e | e <;> rw [e] at hv
      · unfold basicEdges at hv
        split_ifs at hv with hq
        · exact hreq hv
        · exact hs.neg_le (fun j hj => hq ⟨j, hj⟩) hv
      · obtain ⟨j, -, -, hj⟩ := exists_of_linkArc_eq hv
        have := hlow j
        have : N.lower j = v := by exact_mod_cast hj
        omega)
    (isLowerPotential_iff.mp (IsLowerPotential.anti hpot (basicEdges_ge hO)))
  exact ⟨s, h₁, isLowerPotential_iff.mpr h₂⟩

/-- The potential stays within `n * W` of the first one's bounds. -/
theorem Small.natAbs_le {H : ℕ} (hs : N.Small W h₀ O h) {s : Fin n → ℤ}
    (hs₁ : ∀ p, 0 ≤ s p ∧ s p ≤ n * W) (hs₂ : N.IsLowerPotential (N.basicEdges O) s)
    (hH : ∀ p, (h₀ p).natAbs ≤ H) (p : Fin n) : (h p).natAbs ≤ H + n * W := by
  have h₁ := hs.greatest (s := fun p => s p - (n * W + H))
    ⟨fun p q => by
      cases e : N.basicEdges O p q with
      | top => simp
      | coe v =>
        have := hs₂.ordinary p q
        rw [e] at this
        have : s q ≤ s p + v := by exact_mod_cast this
        exact_mod_cast (by omega : s q - (n * W + H) ≤ s p - (n * W + H) + v),
      fun k => by have := hs₂.lower k; omega⟩
    (fun p => by have := hs₁ p; have := hH p; omega) p
  have h₂ := hs.le p
  have h₃ := hs₁ p
  have h₄ := hH p
  zify at h₄ ⊢
  rw [abs_le] at h₄ ⊢
  constructor <;> linarith

/-- An edge is at least `-n * W`. -/
private theorem neg_le_of_potential {s : Fin n → ℤ} (hs₁ : ∀ p, 0 ≤ s p ∧ s p ≤ n * W)
    {p q : Fin n} {v : ℤ} (hv : s q ≤ s p + v) : -((n * W : ℕ) : ℤ) ≤ v := by
  have h₁ := hs₁ p
  have h₂ := hs₁ q
  push_cast
  linarith

section Round

variable {r : Rounds n m ℤ} {k : Fin m}

private theorem repair_bounds {O : Fin n → Fin n → WithTop ℤ} {h h' : Vector ℤ n} {a : Fin n}
    (hh : ∀ p q, q ≠ a → ((h[q] : ℤ) : WithTop ℤ) ≤ (h[p] : ℤ) + min (O p q) (N.lowerArc p q))
    (hrep : N.repair O h a = some h') : (∀ v : Fin n, h'[v] ≤ h[v]) ∧
      ∀ {s : Fin n → ℤ}, N.IsLowerPotential O s → (∀ v : Fin n, s v ≤ h[v]) →
        ∀ v : Fin n, s v ≤ h'[v] := by
  unfold repair at hrep
  extract_lets b d h'' at hrep
  split_ifs at hrep
  obtain rfl : h'' = h' := Option.some.inj hrep
  have hv (v : Fin n) : h''[v] = (min ((h[v] : ℤ) : WithTop ℤ) d[v]).untopD 0 := by simp [h'']
  refine ⟨fun v => ?_, fun {s} hs hsh v => ?_⟩
  · rw [hv]
    cases d[v] with
    | top => simp
    | coe w => rw [← WithTop.coe_min, WithTop.untopD_coe]; exact min_le_left _ _
  · rw [hv]
    cases e : d[v] with
    | top => simpa using hsh v
    | coe w =>
      rw [← WithTop.coe_min, WithTop.untopD_coe]
      refine le_min (hsh v) ((boundedSearch_spec (neg_le_neg_add_repairArc (h := (h[·])) hh)
        (Δ := (h[·])) (R := fun v w => s v ≤ w) (fun {p q v w} hv hw _ => ?_)
        (d₀ := .ofFn fun v => if v = a then b else ⊤) fun {p w} hw => ?_).2.1 e)
      · split_ifs at hv
        · exact absurd hv WithTop.top_ne_coe
        · have := isLowerPotential_iff.mp hs q p
          rw [hv] at this
          have : s p ≤ s q + v := by exact_mod_cast this
          omega
      · simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at hw
        split_ifs at hw with hp
        · subst hp
          have : (s p : WithTop ℤ) ≤ b := Finset.le_inf fun u _ =>
            (hs.ordinary u p).trans (add_le_add_left (WithTop.coe_le_coe.mpr (hsh u)) _)
          rw [hw] at this
          exact_mod_cast this
        · exact absurd hw WithTop.top_ne_coe

/-- **A round keeps the numbers small.** -/
theorem Small.round (hs : N.Small W h₀ r.edge (r.pot[·]))
    (hr : N.IsLowerPotential r.edge (r.pot[·])) (hlow : N.lower k ≤ W)
    (hA : ¬ N.IsContingent (N.act k)) {pot : Vector ℤ n}
    (hpot : N.repair (N.shorten r.edge k ((N.close r k)[·])) r.pot (N.act k) = some pot) :
    N.Small W h₀ (N.shorten r.edge k ((N.close r k)[·])) (pot[·]) := by
  set O' := N.shorten r.edge k ((N.close r k)[·]) with hO'
  have hle (p q) : O' p q ≤ r.edge p q := by
    simp only [hO', shorten]
    split_ifs with h₁ h₂
    exacts [h₁ ▸ N.close_le r k p, min_le_left _ _, le_rfl]
  -- A potential of the new basic edges fits all old edges.
  have hold {s : Fin n → ℤ} (h : N.IsLowerPotential (N.basicEdges O') s) :
      N.IsLowerPotential r.edge s := hs.basic (IsLowerPotential.anti h fun p q => by
    unfold basicEdges
    split_ifs
    exacts [le_rfl, hle p q])
  have hnew {s : Fin n → ℤ} (h : N.IsLowerPotential (N.basicEdges O') s) :
      N.IsLowerPotential O' s := by
    refine ⟨fun p q => ?_, h.lower⟩
    by_cases hq : ∃ j, N.tgt j = q
    · by_cases hqk : q = N.tgt k
      · rw [hqk, hO', shorten_tgt]
        exact hr.le_close (hold h) k p
      · rw [hO', shorten_of_ne hqk fun e => hA (e ▸ hq)]
        exact (hold h).ordinary p q
    · simpa [basicEdges, hq] using h.ordinary p q
  obtain ⟨h₁, h₂⟩ := repair_bounds (fun p q hq => by
    simpa only [fetch_reduce] using le_add_min_reduce hr k p q hq) hpot
  refine ⟨fun {p q v} hq hv => ?_, hnew, fun h hs₀ => h₂ (hnew h)
    (hs.greatest (IsLowerPotential.anti h fun p q => ?_) hs₀), fun p => (h₁ p).trans (hs.le p)⟩
  · by_cases hqa : q = N.act k
    · simp only [hO', shorten, ite_eq_right (hq k).symm, ite_eq_left hqa] at hv
      rcases min_choice (r.edge p q) (((N.close r k)[p]).map
        fun v => max (v - N.upper k) (-N.lower k)) with e | e <;> rw [e] at hv
      · exact hs.neg_le hq hv
      · cases e' : (N.close r k)[p] with
        | top => simp [e'] at hv
        | coe w =>
          rw [e', WithTop.map_coe, WithTop.coe_inj] at hv
          have := le_max_right (w - N.upper k) (-N.lower k)
          omega
    · rw [hO', shorten_of_ne (hq k).symm hqa] at hv
      exact hs.neg_le hq hv
  · unfold basicEdges
    split_ifs
    exacts [le_rfl, hle p q]

/-- **The lengths grow slowly.** A round makes them longer by at most `W`. -/
private theorem Tables.le_of_mem_records_shorten {T : Tables n m} {M : ℕ}
    (hT : T.Represents N r.edge) (hr : N.IsLowerPotential r.edge (r.pot[·]))
    (hW : ∀ j, N.lower j ≤ M) (hk : 0 ≤ N.lower k) (hk' : 0 ≤ N.upper k) (hU : N.upper k ≤ W)
    (hM : ∀ {p q} {c : ℤ}, (p, q, (c : WithTop ℤ)) ∈ T.records N → c ≤ M) {p q : Fin n} {c : ℤ}
    (hc : (p, q, (c : WithTop ℤ)) ∈ (T.shorten N k ((N.close r k)[·])).records N) :
    c ≤ M + W := by
  have hO {p q : Fin n} {v : ℤ} (h : r.edge p q = v) : v ≤ M := hM (mem_records.mpr (hT.has h))
  have hclose {p : Fin n} {w : ℤ} (e : (N.close r k)[p] = w) : w ≤ M + W := by
    refine (boundedSearch_spec (hr.le_closingArc k)
      (R := fun _ w => w ≤ (M + W : ℤ)) (fun {p q v w} hv _ hlt => ?_)
      fun {p w} hw => ?_).2.1 e
    · have : v ≤ M := by
        unfold closingArc at hv
        split_ifs at hv with h₁ h₂
        · obtain ⟨j, -, -, hj⟩ := exists_of_linkArc_eq hv
          split_ifs at hj
          · exact absurd hj WithTop.top_ne_coe
          · have : N.lower j = v := by exact_mod_cast hj
            exact this ▸ hW j
        · exact absurd hv WithTop.top_ne_coe
        · exact hO hv
      omega
    · simp only [Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta] at hw
      have := hO hw
      omega
  rcases mem_records.mp hc with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
  · have := hM (mem_records.mpr (.inl h))
    omega
  · by_cases hjk : j = k
    · subst hjk
      exact hclose (by simpa [shorten] using h)
    · have := hM (mem_records.mpr (.inr (.inl ⟨j, hj, by simpa [shorten, hjk] using h⟩)))
      omega
  · by_cases hjk : j = k
    · subst hjk
      have h : min (T.start j p) (((N.close r j)[p]).map
          fun v => max (v - N.upper j) (-N.lower j)) = c := by simpa [shorten] using h
      rcases min_choice (T.start j p) (((N.close r j)[p]).map
        fun v => max (v - N.upper j) (-N.lower j)) with e | e <;> rw [e] at h
      · have := hM (mem_records.mpr (.inr (.inr ⟨j, hj, h⟩)))
        omega
      · cases e' : (N.close r j)[p] with
        | top => simp [e'] at h
        | coe w =>
          rw [e', WithTop.map_coe, WithTop.coe_inj] at h
          have := hclose e'
          omega
    · have := hM (mem_records.mpr (.inr (.inr ⟨j, hj, by simpa [shorten, hjk] using h⟩)))
      omega

/-- The new lengths are at least `-n * W`, even before the potential is repaired. -/
private theorem Tables.neg_le_of_mem_records_shorten {T : Tables n m} (hT : T.Represents N r.edge)
    (hs : N.Small W h₀ r.edge (r.pot[·])) (hr : N.IsLowerPotential r.edge (r.pot[·]))
    (hO : ∀ p q, r.edge p q ≤ N.req p q) (hreq : ∀ {p q} {v : ℤ}, N.req p q = v → -(W : ℤ) ≤ v)
    (hlow : ∀ k, -(W : ℤ) ≤ N.lower k) (hk : N.lower k ≤ W) {p q : Fin n} {c : ℤ}
    (hc : (p, q, (c : WithTop ℤ)) ∈ (T.shorten N k ((N.close r k)[·])).records N) :
    -((n * W : ℕ) : ℤ) ≤ c := by
  obtain ⟨s, hs₁, hs₂⟩ := hs.exists_potential hr hO hreq hlow
  have hpot := hs.basic hs₂
  have hold {q : Fin n} (h : T.Has N p q c) : -((n * W : ℕ) : ℤ) ≤ c :=
    neg_le_of_potential hs₁ (p := p) (q := q) (by
      exact_mod_cast (hpot.ordinary p q).trans (add_le_add_right (hT.le h) _))
  rcases mem_records.mp hc with h | ⟨j, hj, h⟩ | ⟨j, hj, h⟩
  · exact hold (.inl h)
  · by_cases hjk : j = k
    · subst hjk
      have h : (N.close r j)[p] = c := by simpa [shorten] using h
      have := hr.le_close hpot j p
      rw [h] at this
      exact neg_le_of_potential hs₁ (p := p) (q := N.tgt j) (by exact_mod_cast this)
    · exact hold (.inr (.inl ⟨j, hj, by simpa [shorten, hjk] using h⟩))
  · by_cases hjk : j = k
    · subst hjk
      have h : min (T.start j p) (((N.close r j)[p]).map
          fun v => max (v - N.upper j) (-N.lower j)) = c := by simpa [shorten] using h
      rcases min_choice (T.start j p) (((N.close r j)[p]).map
        fun v => max (v - N.upper j) (-N.lower j)) with e | e <;> rw [e] at h
      · exact hold (.inr (.inr ⟨j, hj, h⟩))
      · cases e' : (N.close r j)[p] with
        | top => simp [e'] at h
        | coe w =>
          rw [e', WithTop.map_coe, WithTop.coe_inj] at h
          have h₁ := le_max_right (w - N.upper j) (-N.lower j)
          have h₂ : W ≤ n * W := Nat.le_mul_of_pos_left W p.pos
          zify at h₂
          push_cast
          omega
    · exact hold (.inr (.inr ⟨j, hj, by simpa [shorten, hjk] using h⟩))

/-- The numbers in the network are at most `W`, and the lower bounds are not negative. -/
structure Within (N : STNU (Fin n) (Fin m) ℤ) (W : ℕ) : Prop where
  req {p q : Fin n} {v : ℤ} : N.req p q = v → v.natAbs ≤ W
  lower_nonneg (k : Fin m) : 0 ≤ N.lower k
  lower_le (k : Fin m) : N.lower k ≤ N.upper k
  upper_le (k : Fin m) : N.upper k ≤ W

/-- What holds before each round for the tables `T`, after `i` rounds from the potential `h₀`. -/
structure Tracks (N : STNU (Fin n) (Fin m) ℤ) (W : ℕ) (h₀ : Fin n → ℤ) (i : ℕ) (T : Tables n m)
    (r : Rounds n m ℤ) : Prop where
  represents : T.Represents N r.edge
  pot : N.IsLowerPotential r.edge (r.pot[·])
  small : N.Small W h₀ r.edge (r.pot[·])
  le (p q : Fin n) : r.edge p q ≤ N.req p q
  records_le {p q : Fin n} {c : ℤ} : (p, q, (c : WithTop ℤ)) ∈ T.records N → c ≤ (i + 1) * W

variable {T : Tables n m} {i : ℕ}

/-- **A round keeps what the program needs.** -/
theorem Tracks.round (h : N.Tracks W h₀ i T r) (hW : N.Within W)
    (hA : ¬ N.IsContingent (N.act k)) {pot : Vector ℤ n}
    (hpot : N.repair (fun p q => fetch finProdFinEquiv (N.reduce r k) (p, q)) r.pot (N.act k) =
      some pot) (todo stack : List (Fin m)) :
    N.Tracks W h₀ (i + 1) (T.shorten N k ((N.close r k)[·])) ⟨N.reduce r k, pot, todo, stack⟩ := by
  have hedge : Rounds.edge ⟨N.reduce r k, pot, todo, stack⟩ =
      N.shorten r.edge k ((N.close r k)[·]) := by
    funext p q
    exact N.fetch_reduce r k p q
  have hspec := repair_spec hA (le_add_min_reduce h.pot k)
  rw [hpot] at hspec
  have hU := hW.upper_le k
  have hL := hW.lower_le k
  have hL₀ := hW.lower_nonneg k
  have hW' : (W : ℤ) ≤ (i + 1) * W := le_mul_of_one_le_left (by positivity) (by omega)
  refine ⟨(h.represents.reduce fun e => hA ⟨k, e.symm⟩).1, hspec, ?_, fun p q => ?_,
    fun {p q c} hc => ?_⟩
  · rw [hedge]
    refine h.small.round h.pot (by omega) hA ?_
    rw [← hpot]
    congr 1
    funext p q
    exact (N.fetch_reduce r k p q).symm
  · refine le_trans ?_ (h.le p q)
    rw [hedge]
    unfold shorten
    split_ifs with h₁ h₂
    exacts [h₁ ▸ N.close_le r k p, min_le_left _ _, le_rfl]
  · have := Tables.le_of_mem_records_shorten (M := (i + 1) * W) (W := W) h.represents h.pot
      (fun j => by have := hW.lower_le j; have := hW.upper_le j; push_cast; omega) hL₀ (by omega)
      hU (fun hc => by push_cast; exact h.records_le hc) hc
    push_cast at this ⊢
    linarith

/-- The potential stays bounded. -/
theorem Tracks.natAbs_pot_le (h : N.Tracks W h₀ i T r) (hW : N.Within W) {H : ℕ}
    (hH : ∀ p, (h₀ p).natAbs ≤ H) (p : Fin n) : (r.pot[p]).natAbs ≤ H + n * W := by
  obtain ⟨s, h₁, h₂⟩ := h.small.exists_potential h.pot h.le
    (fun hv => by have := hW.req hv; omega) fun k => by have := hW.lower_nonneg k; omega
  exact h.small.natAbs_le h₁ h₂ hH p

/-- The lengths in the tables stay bounded. -/
theorem Tracks.natAbs_le (h : N.Tracks W h₀ i T r) (hW : N.Within W) {p q : Fin n} {c : ℤ}
    (hc : (p, q, (c : WithTop ℤ)) ∈ T.records N) : c.natAbs ≤ (n + i + 1) * W := by
  obtain ⟨s, h₁, h₂⟩ := h.small.exists_potential h.pot h.le
    (fun hv => by have := hW.req hv; omega) fun k => by have := hW.lower_nonneg k; omega
  have hle := ((h.small.basic h₂).ordinary p q).trans
    (add_le_add_right (h.represents.le (Tables.mem_records.mp hc)) _)
  have h₃ := neg_le_of_potential h₁ (p := p) (q := q) (v := c) (by exact_mod_cast hle)
  have h₄ := h.records_le hc
  have h₅ : (0 : ℤ) ≤ n * W := by positivity
  have h₆ : (0 : ℤ) ≤ (i + 1) * W := by positivity
  push_cast at h₃
  zify
  rw [abs_le]
  constructor <;> linarith

/-- The new lengths are bounded even before the potential is repaired. -/
theorem Tracks.natAbs_shorten_le (h : N.Tracks W h₀ i T r) (hW : N.Within W) {p q : Fin n}
    {c : ℤ} (hc : (p, q, (c : WithTop ℤ)) ∈ (T.shorten N k ((N.close r k)[·])).records N) :
    c.natAbs ≤ (n + i + 2) * W := by
  have hU := hW.upper_le k
  have hL := hW.lower_le k
  have hL₀ := hW.lower_nonneg k
  have hW' : (W : ℤ) ≤ (i + 1) * W := le_mul_of_one_le_left (by positivity) (by omega)
  have h₄ := Tables.le_of_mem_records_shorten (M := (i + 1) * W) (W := W) h.represents h.pot
    (fun j => by have := hW.lower_le j; have := hW.upper_le j; push_cast; omega) hL₀ (by omega)
    hU (fun hc => by push_cast; exact h.records_le hc) hc
  have h₃ := Tables.neg_le_of_mem_records_shorten h.represents h.small h.pot h.le
    (fun hv => by have := hW.req hv; omega) (fun k => by have := hW.lower_nonneg k; omega)
    (by omega) hc
  have h₅ : (0 : ℤ) ≤ n * W := by positivity
  push_cast at h₃ h₄
  zify
  rw [abs_le]
  constructor <;> linarith

end Round

end Cslib.Algorithms.TemporalNetworks.STNU
