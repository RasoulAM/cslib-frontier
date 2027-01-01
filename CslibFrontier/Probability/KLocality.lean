/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.Entropy
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.DependsOn
import CslibFrontier.Foundations.Data.ENat.IInf
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map

/-!
# Marginals on dependent products and Boolean localization complexity

Each site `i` has its own alphabet `μ i`. Fix all marginals of order at most `k`. A law is
`IsKLocal` if it maximizes Shannon entropy in this fiber. Equivalently, one can specify any
sufficient collection of such scopes. Adding the remaining scopes only shrinks the fiber,
and the family of all scopes is finite.

A marginal homomorphism maps one law to another and takes competitors to competitors.
A bisimulation makes the two maps inverse on compatible distributions. No bijection of the
ambient alphabets is required. The interaction order counts sites. Only the Boolean
specialization below interprets a hidden site as one bit.

## Main definitions

* `Cslib.BitString.SameMarginals` compares full marginal tables, including their zeros.
* `Cslib.BitString.IsKLocal` uses Shannon entropy in bits.
* `MarginalHom` and `MarginalEquiv` have scoped notation `p ⟶ₘ[k, l] q` and `p ≈ₘ[k, l] q`.
* `LocalLiftOn` admits different alphabets at all visible and hidden sites.
* `Cslib.BitString.LocalLift` specializes a typed joint law to visible and hidden bits.
* `Cslib.BitString.localizationComplexity` is the hidden bit minimum `Lₖ(P)`. Joint laws may
  have zeros and hidden bits may interact. The value is infinite if no lift exists.

## Main results

* `MarginalEquiv.isKLocal_iff` transports locality along reversible changes of representation.
* `marginalEquiv_recode` only requires a decoder on symbols that occur, at positive order.
* `localizationComplexity_le_iff` recovers an actual lift from any finite upper bound.
* `localizationComplexity_eq_zero_iff` characterizes zero cost.
* `localizationComplexity_antitone` compares interaction orders.

## References

* [Schlesinger and Grochow][SchlesingerGrochow2026], lines 392–426 of `main.tex`,
  definitions of marginal model, local distribution and localization complexity.
  The manuscript writes `LCₖ` and defines the minimum for `k ≥ 2`. We also allow smaller orders.
  Dependent alphabets and maps of marginal fibers extend the Boolean definitions here.
-/

public section

namespace Cslib.BitString

open Cslib.Probability.PMF

variable {ι κ τ : Type*} {k l m : ℕ} {μ : ι → Type*} {ν : κ → Type*} {ξ : τ → Type*}
  {p q : PMF (∀ i, μ i)} {r : PMF (∀ j, ν j)} {t : PMF (∀ a, ξ a)}

/-- Equality in law after observing any set of at most `k` coordinates. -/
@[expose] def SameMarginals (k : ℕ) (p q : PMF (∀ i, μ i)) : Prop :=
  ∀ s : Set ι, s.encard ≤ k → p.map s.domRestrict = q.map s.domRestrict

/-- A statistic of at most `k` sites has the same law under both distributions. -/
theorem SameMarginals.map_eq {β : Type*} (h : SameMarginals k p q)
    {s : Set ι} (hs : s.encard ≤ k) {f : (∀ i, μ i) → β} (hf : DependsOn f s) :
    p.map f = q.map f := by
  let : Nonempty β := ⟨f p.support_nonempty.choose⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.mp hf
  rw [← PMF.map_comp, ← PMF.map_comp, h s hs]

/-- Pulling back the coordinates, even with repetitions, preserves marginal agreement. -/
theorem SameMarginals.comp (h : SameMarginals k p q) (u : κ → ι) :
    SameMarginals k (p.map fun x j => x (u j)) (q.map fun x j => x (u j)) := by
  intro s hs
  rw [PMF.map_comp, PMF.map_comp]
  apply h.map_eq ((Set.encard_image_le u s).trans hs)
  exact fun _ _ hxy => funext fun i => hxy (u i) ⟨i, i.property, rfl⟩

/-- Local marginals determine the expectation of every local real score. -/
theorem SameMarginals.sum_eq [Fintype ι] [DecidableEq ι] [∀ i, Fintype (μ i)]
    (h : SameMarginals k p q)
    {s : Set ι} (hs : s.encard ≤ k) {f : (∀ i, μ i) → ℝ} (hf : DependsOn f s) :
    ∑ x, (p x).toReal * f x = ∑ x, (q x).toReal * f x := by
  classical
  let := Fintype.ofFinite s
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.mp hf
  simp only [Function.comp_apply]
  rw [← sum_map_mul p s.domRestrict g, ← sum_map_mul q s.domRestrict g, h s hs]

/-- Every supported pattern on at most `k` sites occurs in the other law. -/
theorem SameMarginals.exists_eqOn (h : SameMarginals k p q) {s : Set ι} (hs : s.encard ≤ k)
    {x : ∀ i, μ i} (hx : x ∈ q.support) :
    ∃ y ∈ p.support, ∀ ⦃i⦄, i ∈ s → y i = x i := by
  have hm : s.domRestrict x ∈ (p.map s.domRestrict).support := by
    rw [h s hs, PMF.support_map]
    exact ⟨x, hx, rfl⟩
  rw [PMF.support_map] at hm
  obtain ⟨y, hy, he⟩ := hm
  exact ⟨y, hy, fun i hi => congrFun he ⟨i, hi⟩⟩

/-- A deterministic change of representation from the order-`k` observations of
`p` to the order-`l` observations of `r`. It must transport the whole marginal
fiber. It need not preserve entropy or be invertible. -/
structure MarginalHom (k l : ℕ) (p : PMF (∀ i, μ i)) (r : PMF (∀ j, ν j)) where
  /-- Recode a complete assignment. -/
  toFun : (∀ i, μ i) → ∀ j, ν j
  /-- Transport the distinguished law. -/
  map_eq : p.map toFun = r
  /-- Matching every source table suffices to match every target table. -/
  preserves : ∀ ⦃q⦄, SameMarginals k p q → SameMarginals l r (q.map toFun)

/-- A deterministic map respecting the given marginal observations. -/
scoped notation:25 p:26 " ⟶ₘ[" k ", " l "] " r:26 => MarginalHom k l p r

namespace MarginalHom

/-- The identity preserves every observation. -/
@[expose] def id (k : ℕ) (p : PMF (∀ i, μ i)) : p ⟶ₘ[k, k] p where
  toFun := _root_.id
  map_eq := PMF.map_id p
  preserves := by
    intro q h
    rwa [PMF.map_id]

/-- Compose changes of representation, keeping the intermediate order explicit. -/
@[expose] def comp (g : r ⟶ₘ[l, m] t) (f : p ⟶ₘ[k, l] r) : p ⟶ₘ[k, m] t where
  toFun := g.toFun ∘ f.toFun
  map_eq := by rw [← PMF.map_comp, f.map_eq, g.map_eq]
  preserves := by
    intro q h
    rw [← PMF.map_comp]
    exact g.preserves (f.preserves h)

/-- It suffices that every small output view reads one allowed input scope.
The map can combine several input symbols into a single output symbol. -/
@[expose] def ofScopes (p : PMF (∀ i, μ i)) (k l : ℕ) (f : (∀ i, μ i) → ∀ j, ν j)
    (hf : ∀ s : Set κ, s.encard ≤ l →
      ∃ u : Set ι, u.encard ≤ k ∧ DependsOn (s.domRestrict ∘ f) u) :
    p ⟶ₘ[k, l] p.map f where
  toFun := f
  map_eq := rfl
  preserves := by
    intro q h s hs
    obtain ⟨u, hu, hd⟩ := hf s hs
    rw [PMF.map_comp, PMF.map_comp]
    exact h.map_eq hu hd

/-- The decoder recovers every compatible law. It can act arbitrarily on
unreachable words and need not preserve the target marginal fiber. -/
@[expose] def DecodedBy (f : p ⟶ₘ[k, l] r) (g : (∀ j, ν j) → ∀ i, μ i) : Prop :=
  ∀ ⦃q⦄, SameMarginals k p q → (q.map f.toFun).map g = q

theorem DecodedBy.comp {f : p ⟶ₘ[k, l] r} {g : (∀ j, ν j) → ∀ i, μ i}
    {u : r ⟶ₘ[l, m] t} {v : (∀ a, ξ a) → ∀ j, ν j}
    (h : f.DecodedBy g) (h' : u.DecodedBy v) :
    (u.comp f).DecodedBy (g ∘ v) := by
  intro q hq
  simp only [MarginalHom.comp, ← PMF.map_comp, h' (f.preserves hq), h hq]

end MarginalHom

/-- Two descriptions are equivalent when a pair of marginal homomorphisms
undo each other on both fibers. The alphabets and observation orders may differ. -/
@[expose] def MarginalEquiv (k l : ℕ) (p : PMF (∀ i, μ i)) (r : PMF (∀ j, ν j)) : Prop :=
  ∃ (f : p ⟶ₘ[k, l] r) (g : r ⟶ₘ[l, k] p), f.DecodedBy g.toFun ∧ g.DecodedBy f.toFun

/-- Bisimilarity for two marginal observation orders. -/
scoped notation:50 p:51 " ≈ₘ[" k ", " l "] " r:51 => MarginalEquiv k l p r

@[refl] theorem MarginalEquiv.refl (k : ℕ) (p : PMF (∀ i, μ i)) : p ≈ₘ[k, k] p := by
  have h : (MarginalHom.id k p).DecodedBy id := by
    intro q _
    simp only [MarginalHom.id, PMF.map_id]
  exact ⟨MarginalHom.id k p, MarginalHom.id k p, h, h⟩

@[symm] theorem MarginalEquiv.symm (h : p ≈ₘ[k, l] r) : r ≈ₘ[l, k] p := by
  obtain ⟨f, g, hgf, hfg⟩ := h
  exact ⟨g, f, hfg, hgf⟩

theorem MarginalEquiv.trans (h : p ≈ₘ[k, l] r) (h' : r ≈ₘ[l, m] t) : p ≈ₘ[k, m] t := by
  obtain ⟨f, g, hgf, hfg⟩ := h
  obtain ⟨u, v, hvu, huv⟩ := h'
  exact ⟨u.comp f, g.comp v, hgf.comp hvu, huv.comp hfg⟩

instance : Trans (MarginalEquiv (μ := μ) (ν := ν) k l)
    (MarginalEquiv (μ := ν) (ν := ξ) l m) (MarginalEquiv k m) :=
  ⟨MarginalEquiv.trans⟩

/-- At fixed order on a fixed product this is an ordinary equivalence relation. -/
theorem marginalEquiv_equivalence (μ : ι → Type*) (k : ℕ) :
    Equivalence (MarginalEquiv (μ := μ) (ν := μ) k k) :=
  ⟨MarginalEquiv.refl k, MarginalEquiv.symm, MarginalEquiv.trans⟩

section Recoding

variable {α : ι → Type*}

/-- Recoding each symbol separately preserves all marginal orders. -/
@[expose] def MarginalHom.recode (k : ℕ) (p : PMF (∀ i, μ i)) (f : ∀ i, μ i → α i) :
    p ⟶ₘ[k, k] p.map (fun x i => f i (x i)) :=
  MarginalHom.ofScopes p k k _ fun s hs =>
    ⟨s, hs, fun _ _ h => funext fun i => congrArg (f i) (h i i.property)⟩

private theorem recode_roundtrip (hk : 1 ≤ k) (f : ∀ i, μ i → α i) (g : ∀ i, α i → μ i)
    (h : ∀ x ∈ p.support, ∀ i, g i (f i (x i)) = x i) (hq : SameMarginals k p q) :
    (q.map (fun x i => f i (x i))).map (fun y i => g i (y i)) = q := by
  rw [PMF.map_comp]
  refine (map_congr_on_support q _ _ ?_).trans (PMF.map_id q)
  intro x hx
  funext i
  obtain ⟨y, hy, he⟩ := hq.exists_eqOn (s := {i}) (by simpa using hk) hx
  change g i (f i (x i)) = x i
  rw [← he (Set.mem_singleton_self i)]
  exact h y hy i

/-- At positive order a coordinatewise code only needs a decoder on occurring
symbols. Singleton tables rule out every unused symbol for every competitor.
At order zero adding unused symbols can increase the maximum entropy. -/
theorem marginalEquiv_recode (hk : 1 ≤ k) (f : ∀ i, μ i → α i) (g : ∀ i, α i → μ i)
    (h : ∀ x ∈ p.support, ∀ i, g i (f i (x i)) = x i) :
    p ≈ₘ[k, k] p.map (fun x i => f i (x i)) := by
  let e := MarginalHom.recode k p f
  let r := p.map (fun x i => f i (x i))
  have he : r.map (fun y i => g i (y i)) = p :=
    recode_roundtrip hk f g h (fun _ _ => rfl)
  let d : r ⟶ₘ[k, k] p := ⟨_, he, by
    intro q hq
    simpa only [MarginalHom.recode, MarginalHom.ofScopes, he] using
      (MarginalHom.recode k r g).preserves hq⟩
  refine ⟨e, d, fun _ hq => recode_roundtrip hk f g h hq, ?_⟩
  intro q hq
  refine recode_roundtrip hk g f ?_ hq
  rw [PMF.support_map]
  rintro _ ⟨x, hx, rfl⟩ i
  exact congrArg (f i) (h x hx i)

end Recoding

/-- A renaming transports both fibers, with no common alphabet required. -/
theorem MarginalEquiv.reindex (k : ℕ) (p : PMF (∀ i, μ i)) (e : κ ≃ ι) :
    p ≈ₘ[k, k] p.map (fun x j => x (e j)) := by
  let E := Equiv.piCongrLeft μ e
  let f : p ⟶ₘ[k, k] p.map E.symm := ⟨E.symm, rfl, fun _ h => h.comp e⟩
  have he (q : PMF (∀ i, μ i)) : (q.map E.symm).map E = q := by
    rw [PMF.map_comp, E.self_comp_symm, PMF.map_id]
  let g : p.map E.symm ⟶ₘ[k, k] p := ⟨E, he p, by
    intro q h
    let a := MarginalHom.ofScopes (p.map E.symm) k k E (by
      intro s hs
      refine ⟨e.symm '' s, (Set.encard_image_le _ _).trans hs, ?_⟩
      intro x y hxy
      funext ⟨i, hi⟩
      change E x i = E y i
      obtain ⟨j, rfl⟩ := e.surjective i
      rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
      exact hxy _ ⟨_, hi, e.symm_apply_apply j⟩)
    simpa only [he, a, MarginalHom.ofScopes] using a.preserves h⟩
  refine ⟨f, g, fun q _ => he q, ?_⟩
  intro q _
  change (q.map E).map E.symm = q
  rw [PMF.map_comp, E.symm_comp_self, PMF.map_id]

variable [Finite ι] [∀ i, Finite (μ i)]

/-- `p` maximizes entropy among laws with its marginals up to order `k`. -/
@[expose] def IsKLocal (k : ℕ) (p : PMF (∀ i, μ i)) : Prop :=
  ∀ q, SameMarginals k p q → entropy q ≤ entropy p

/-- A larger order imposes more constraints on competitors. -/
theorem IsKLocal.mono (hp : IsKLocal k p) (hkm : k ≤ m) : IsKLocal m p :=
  fun q h => hp q fun s hs => h s (hs.trans (Nat.cast_le.mpr hkm))

/-- Observing the full assignment determines the law. -/
theorem isKLocal_of_card_le (hk : Nat.card ι ≤ k) (p : PMF (∀ i, μ i)) : IsKLocal k p := by
  intro q h
  have he := h.map_eq (s := Set.univ) (by
    rw [← Set.coe_ncard_eq_encard, Set.ncard_univ]
    exact Nat.cast_le.mpr hk) (dependsOn_univ id)
  rw [PMF.map_id, PMF.map_id] at he
  exact (congrArg entropy he).ge

-- A fixed bit is local at order one. At order zero a fair bit beats it.
private example : ¬ IsKLocal 0 (PMF.pure (fun _ : Unit => true)) := by
  intro hp
  have h := hp (uniformOfFintype (Unit → Bool)) (by
    intro s hs
    have he : s = ∅ := Set.encard_eq_zero.mp (by simpa using hs)
    subst s
    have hconst : (∅ : Set Unit).domRestrict (π := fun _ => Bool) =
        Function.const (Unit → Bool) (fun _ => false) := by
      funext x i
      exact i.property.elim
    rw [hconst, PMF.map_const, PMF.map_const])
  have h' : (1 : ℝ) ≤ 0 := by simpa using h
  exact one_pos.not_ge h'

section Transport

variable [Finite κ] [∀ j, Finite (ν j)]

/-- A deterministic homomorphism cannot increase entropy. -/
theorem MarginalHom.entropy_le (f : p ⟶ₘ[k, l] r) : entropy r ≤ entropy p :=
  f.map_eq ▸ entropy_map_le p f.toFun

/-- Equivalent descriptions carry exactly the same entropy. -/
theorem MarginalEquiv.entropy_eq (h : p ≈ₘ[k, l] r) : entropy p = entropy r := by
  obtain ⟨f, g, _, _⟩ := h
  exact le_antisymm g.entropy_le f.entropy_le

/-- It suffices to decode every source competitor to pull maximal entropy back.
This implication uses only one of the two round trips. -/
theorem MarginalHom.DecodedBy.isKLocal {f : p ⟶ₘ[k, l] r} {g : (∀ j, ν j) → ∀ i, μ i}
    (h : f.DecodedBy g) (hr : IsKLocal l r) : IsKLocal k p := by
  intro q hq
  calc
    entropy q = entropy ((q.map f.toFun).map g) := congrArg entropy (h hq).symm
    _ ≤ entropy (q.map f.toFun) := entropy_map_le _ _
    _ ≤ entropy r := hr _ (f.preserves hq)
    _ ≤ entropy p := f.entropy_le

/-- Bisimilar observations give the same answer to the maximum-entropy test. -/
theorem MarginalEquiv.isKLocal_iff (h : p ≈ₘ[k, l] r) : IsKLocal k p ↔ IsKLocal l r := by
  obtain ⟨f, g, hgf, hfg⟩ := h
  exact ⟨hfg.isKLocal, hgf.isKLocal⟩

end Transport

/-- Locality is invariant under renaming coordinates. -/
theorem IsKLocal.reindex [Finite κ] (hp : IsKLocal k p) (e : κ ≃ ι) :
    IsKLocal k (p.map fun x j => x (e j)) :=
  (MarginalEquiv.reindex k p e).isKLocal_iff.mp hp

/-- A local joint law with a prescribed visible marginal. The alphabet of every
visible or hidden coordinate is part of the type. -/
structure LocalLiftOn {H : Type*} [Finite H] (k : ℕ) (A : ι ⊕ H → Type*)
    [∀ i, Finite (A i)] (p : PMF (∀ i, A (.inl i))) where
  /-- The law before summing out hidden coordinates. -/
  joint : PMF (∀ i, A i)
  /-- All coordinates participate in the entropy comparison. -/
  isKLocal : IsKLocal k joint
  /-- The visible projection. -/
  marginal : joint.map (fun z i => z (.inl i)) = p

/-- Forgetting hidden sites is a marginal homomorphism. An inverse needs extra
information, even when the joint law is local. -/
@[expose] def LocalLiftOn.projection {H : Type*} [Finite H] {A : ι ⊕ H → Type*}
    [∀ i, Finite (A i)] {p : PMF (∀ i, A (.inl i))} (L : LocalLiftOn k A p) :
    L.joint ⟶ₘ[k, k] p where
  toFun z i := z (.inl i)
  map_eq := L.marginal
  preserves := by
    intro q h
    have he := h.comp Sum.inl
    rw [L.marginal] at he
    exact he

variable {p : PMF (ι → Bool)}

/-- In Boolean localization every hidden coordinate costs one bit. -/
abbrev LocalLift (k : ℕ) (p : PMF (ι → Bool)) (H : Type*) [Finite H] :=
  LocalLiftOn k (fun _ : ι ⊕ H => Bool) p

/-- Minimum number of hidden bits in a local lift of `p`, or `⊤` if no lift exists. -/
noncomputable def localizationComplexity (k : ℕ) (p : PMF (ι → Bool)) : ℕ∞ :=
  ⨅ (m : ℕ) (_ : LocalLift k p (Fin m)), (m : ℕ∞)

/-- To prove a lower bound, prove it for the size of every lift.
This also handles an empty family of lifts. -/
theorem le_localizationComplexity_iff {c : ℕ∞} :
    c ≤ localizationComplexity k p ↔ ∀ m : ℕ, LocalLift k p (Fin m) → c ≤ m := by
  unfold localizationComplexity
  simp only [le_iInf_iff]

/-- A finite budget is feasible exactly when some lift uses at most that many bits. -/
theorem localizationComplexity_le_iff :
    localizationComplexity k p ≤ m ↔ ∃ l ≤ m, ∃ q : PMF ((ι ⊕ Fin l) → Bool),
      IsKLocal k q ∧ q.map (fun x => x ∘ Sum.inl) = p := by
  unfold localizationComplexity
  simp only [ENat.iInf_le_natCast_iff, ENat.natCast_le_natCast]
  constructor
  · rintro ⟨l, L, hl⟩
    exact ⟨l, hl, L.joint, L.isKLocal, L.marginal⟩
  · rintro ⟨l, hl, q, hq, he⟩
    exact ⟨l, ⟨q, hq, he⟩, hl⟩

/-- A joint law with arbitrary finite hidden wire names gives a bound by their cardinality. -/
theorem IsKLocal.localizationComplexity_map_inl_le {H : Type*} [Finite H]
    {r : PMF ((ι ⊕ H) → Bool)} (hr : IsKLocal k r) :
    localizationComplexity k (r.map fun x => x ∘ Sum.inl) ≤ (Nat.card H : ℕ∞) := by
  let e := Equiv.sumCongr (Equiv.refl ι) (Finite.equivFin H).symm
  refine localizationComplexity_le_iff.mpr ⟨_, le_rfl, _, hr.reindex e, ?_⟩
  rw [PMF.map_comp]
  rfl

/-- No hidden bits are needed exactly for local laws. -/
theorem localizationComplexity_eq_zero_iff : localizationComplexity k p = 0 ↔ IsKLocal k p := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero (R := ℕ∞), localizationComplexity_le_iff]
  constructor
  · rintro ⟨l, hl, q, hq, rfl⟩
    obtain rfl := Nat.eq_zero_of_le_zero hl
    exact hq.reindex (Equiv.sumEmpty ι (Fin 0)).symm
  · intro hp
    refine ⟨0, le_rfl, _, hp.reindex (Equiv.sumEmpty ι (Fin 0)), ?_⟩
    rw [PMF.map_comp]
    exact PMF.map_id p

/-- Increasing the allowed interaction order cannot increase the hidden bit minimum. -/
theorem localizationComplexity_antitone (p : PMF (ι → Bool)) :
    Antitone (fun k => localizationComplexity k p) := by
  intro a b hab
  refine le_localizationComplexity_iff.mpr fun l L => ?_
  exact localizationComplexity_le_iff.mpr
    ⟨l, le_rfl, L.joint, L.isKLocal.mono hab, L.marginal⟩

end Cslib.BitString
