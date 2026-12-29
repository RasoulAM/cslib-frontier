/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.Dynamic.Spec
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.SeedTruncExec
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeModel
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Ports
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.WaitEntries
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRehash.Base
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom

/-!
# Sentinel-Padding Laws and Coupling Extractors (`Dispatch.Core`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5). Provides the pure always-full sentinel-padding key-set transitions, the
scheme-independent joint `(seeds, waitEntries)` coupling laws, and the memory-only state extractors
shared by the multi-port dispatcher, its flat Word-RAM lowering, and the amortized sequence
analysis.

Every quiescent external dictionary state `s` with `(Dictionary.dom s).card ≤ n` is padded with
`n - (Dictionary.dom s).card` sentinel keys to exact internal cardinality `P.cap`. Queries,
present inserts (overwrites), and absent deletes perform zero padded key-set steps; absent inserts
and present deletes always delete before inserting so the intermediate set has size `P.cap - 1`.

## Main definitions

* `castDict`: re-indexes `Dictionary.State U` to `Dictionary.State (canonicalSchedule h).univ`.
* `canonPaddedSet`: canonical always-full padded active key set for an external state `s`.
* `opSwapKeys`: total delete-then-insert padded-key pair `(z, x)` for one `Dynamic.Op U`.
* `minBadLevel`: `noncomputable` minimum failing seed level on `S'`, or `P.depth + 1`.
* `rehashSqCost`: `noncomputable` quadratic rehash-size weight `(P.nFloor ℓ₀) ^ 2` (or `0`).
* `idealStepSeedLaw`: `noncomputable` single-step idealized full-forest seed transition `PMF`.
* `stepWaitPadded`: `noncomputable` scheme-independent waiting-list transition for one padded step.
* `stepSeedWaitLaw`: `noncomputable` joint `(seeds, waitEntries)` transition law for one padded
  step.
* `opSeedWaitLaw`: `noncomputable` joint `(seeds, waitEntries)` transition law for one external
  `Dynamic.Op U`.
* `leafRoundsOf`: `noncomputable` dynamic-matching relocation round count recovered from
  `(seeds, waitEntries)` and the active padded set.
* `coreMemOf`: backing memory of the decoded `PhysPort.core` slice of a flat packed footprint.
* `obsSWMem`: `noncomputable` `(seeds, waitEntries)` extractor from a `base = 0` core memory.
* `obsSW`: `noncomputable` memory-only `(seeds, waitEntries)` extractor from a flat `Data r`.
* `CoreTreeRep`: quiescent `base = 0` core-memory invariant coupling `TreeMemRep` (`padCard = 1`),
  `MatchesExternal`, `WellFormedPadded`, and `sentCount = n - (Dictionary.dom dict).card`.
* `opPhysArgMatch`: register-entry contract on registers `0..2` for a `Dynamic.Op U`.
* `updAmortBound`: `noncomputable` parameterized per-update amortized cost expression in `ℝ≥0∞`.

## Main results

* `card_dom_castDict`: `castDict` preserves domain cardinality.
* `castDict_update`: `castDict` commutes with `Function.update`.
* `paddedDom_eq_canonPaddedSet`: `MatchesExternal` with `sc = n - (Dictionary.dom s).card` pins
  `paddedDom` to `canonPaddedSet h s`.
* `canonPaddedSet_empty`: `canonPaddedSet` of the empty dictionary equals
  `P.paddedDom P.initPaddedDict`.
* `card_canonPaddedSet`: `canonPaddedSet h s` has cardinality `P.cap` whenever
  `(Dictionary.dom s).card ≤ n`.
* `canonPaddedSet_step_of_opSwapKeys_none`: non-swap operations preserve `canonPaddedSet`.
* `opSwapKeys_some_spec`: admissible swap operations delete a present key `z`, insert a fresh key
  `x`, and reach `canonPaddedSet h (Dynamic.step s o).1`.
* `rehashSqCost_le_cap_sq`: `rehashSqCost P g S' ≤ P.cap ^ 2`.
* `idealStepSeedLaw_of_allGoodSeeds`: `idealStepSeedLaw` collapses to `PMF.pure g` when every node
  seed is good on `S'`.
* `stepSeedWaitLaw_map_fst`: the seed marginal of `stepSeedWaitLaw` is `idealStepSeedLaw`.
* `opSeedWaitLaw_map_fst`: the seed marginal of `opSeedWaitLaw` is `PMF.pure sw.1` or the two-step
  `idealStepSeedLaw` composition.
* `obsSWMem_of_treeMemRep`: under `TreeMemRep` at `base = 0`, `obsSWMem` equals
  `(st.seeds, waitEntriesOf P st)`.

## Implementation notes

* `minBadLevel`, `rehashSqCost`, `idealStepSeedLaw`, `stepWaitPadded`, `stepSeedWaitLaw`,
  `opSeedWaitLaw`, `leafRoundsOf`, `obsSWMem`, `obsSW`, and `updAmortBound` are `noncomputable`
  because they depend on classical decidability of seed goodness, `PMF` oracle evaluation, or
  noncomputable routing and seed extraction. The one-line congruence lemma `obsSW_congr_mem` shows
  `obsSW` ignores registers and is omitted from `## Main results`.
* The two-port `Store.Prog coreSig` wrappers and sentinel-counter header frame live in
  `Dispatch.Wrappers`, the seven-port dispatcher lives in `Dispatch.Phys`, and the flat
  `SubroutineCode` lowering lives in `Dispatch.Ops`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

open Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.SubconstantRedundancy.TreeSchedule.TreeState (hasBadSeedOn)
open Layout LeafSort SubtreeSample
open SubtreeRehash (maxLevelStepCost)
open scoped ENNReal

/-! ## Section 1: Always-Full Sentinel-Padding Key Sets and Swap Transitions -/

section Padding

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- Re-index an external dictionary state from `Fin U` to `Fin (canonicalSchedule h).univ` along
`canonicalSchedule_univ` (needed because `canonicalSchedule` is not exposed). -/
@[expose] def castDict (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) : Dictionary.State (canonicalSchedule h).univ :=
  fun u => s ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h)⟩

/-- Re-indexing along `castDict` preserves the number of present keys. -/
theorem card_dom_castDict (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) :
    (Dictionary.dom (castDict h s)).card = (Dictionary.dom s).card := by
  let e : Fin (canonicalSchedule h).univ ↪ Fin U :=
    ⟨fun u => ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h)⟩,
      fun _ _ he => by
        have hv := congrArg Fin.val he
        exact Fin.ext hv⟩
  have hmap : (Dictionary.dom (castDict h s)).map e = Dictionary.dom s := by
    ext u
    simp only [Finset.mem_map, Dictionary.mem_dom_iff_isSome, castDict, e]
    refine ⟨fun ⟨a, ha, hau⟩ => hau ▸ ha, fun hu => ?_⟩
    exact ⟨⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩, hu, Fin.ext rfl⟩
  rw [← hmap, Finset.card_map]

/-- Canonical always-full padded active key set for external state `s`: the embedded real keys in
`Dictionary.dom (castDict h s)` together with the first
`P.cap - (Dictionary.dom (castDict h s)).card` sentinel keys. When `(Dictionary.dom s).card ≤ n`,
this set has exact cardinality `P.cap`; for larger (invalid) domains, the sentinel count truncates
to `0`. -/
@[expose] def canonPaddedSet (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) : Finset (Fin (canonicalSchedule h).paddedUniv) :=
  let P := canonicalSchedule h
  let dict := castDict h s
  let sc := P.cap - (Dictionary.dom dict).card
  (Dictionary.dom dict).map ⟨P.embedReal, P.embedReal_injective⟩ ∪
    (Finset.range sc).attach.map
      ⟨fun i => P.sentinelKey ⟨i.val, (Finset.mem_range.mp i.property).trans_le (Nat.sub_le _ _)⟩,
        fun _ _ he => Subtype.ext (congrArg Fin.val (P.sentinelKey_injective he))⟩

/-- Any internal padded dictionary matching `castDict h s` with sentinel count
`n - (Dictionary.dom s).card` has padded domain `canonPaddedSet h s`. -/
theorem paddedDom_eq_canonPaddedSet {h : ValidRegime U V n R p_min q_min p_max q_max}
    {d : (canonicalSchedule h).PaddedDict} {sc : ℕ} {s : Dictionary.State U}
    (hm : (canonicalSchedule h).MatchesExternal d sc (castDict h s))
    (hsc : sc = n - (Dictionary.dom s).card) :
    (canonicalSchedule h).paddedDom d = canonPaddedSet h s := by
  have hsc' : sc = (canonicalSchedule h).cap - (Dictionary.dom (castDict h s)).card := by
    rw [hsc, canonicalSchedule_cap, card_dom_castDict]
  subst hsc'
  exact (canonicalSchedule h).paddedDom_eq_disjUnion hm

/-- The canonical padded set of the empty dictionary equals `P.paddedDom P.initPaddedDict`. -/
theorem canonPaddedSet_empty (h : ValidRegime U V n R p_min q_min p_max q_max) :
    canonPaddedSet h (Dictionary.empty U) =
      (canonicalSchedule h).paddedDom (canonicalSchedule h).initPaddedDict :=
  (paddedDom_eq_canonPaddedSet (s := Dictionary.empty U)
    (canonicalSchedule h).matchesExternal_initPaddedDict
    (by rw [canonicalSchedule_cap, Dictionary.card_dom_empty, Nat.sub_zero])).symm

/-- Whenever `s` holds at most `n` keys, `canonPaddedSet h s` has exact cardinality `P.cap`. -/
theorem card_canonPaddedSet (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : Dictionary.State U} (hs : (Dictionary.dom s).card ≤ n) :
    (canonPaddedSet h s).card = (canonicalSchedule h).cap := by
  dsimp only [canonPaddedSet]
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_map, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hle : (Dictionary.dom (castDict h s)).card ≤ (canonicalSchedule h).cap := by
      rwa [card_dom_castDict, canonicalSchedule_cap]
    omega
  · simp only [Finset.disjoint_left, Finset.mem_map, not_exists, not_and]
    exact fun _ ⟨u, _, hu⟩ _ _ hi =>
      (canonicalSchedule h).embedReal_ne_sentinelKey u _ (hu.trans hi.symm)

/-- Total delete-then-insert padded-key pair `(z, x)` for the always-full sentinel-padding protocol
on external operation `o` from state `s`:
* `.query _`, present `.insert`, and absent `.delete` return `none` (zero padded key-set steps);
* absent `.insert u _` returns `some (P.sentinelKey ⟨sc - 1, _⟩, P.embedReal u')`;
* present `.delete u` returns `some (P.embedReal u', P.sentinelKey ⟨sc, _⟩)`,

where `sc := P.cap - (Dictionary.dom (castDict h s)).card` and `u'` re-indexes `u` into
`Fin P.univ`. At the invalid boundary `sc = 0`, `sc - 1` truncates to `0`; this definition is
semantically meaningful only under `Dynamic.valid V n s o` and `(Dictionary.dom s).card ≤ n`. -/
@[expose] def opSwapKeys (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) (o : Dynamic.Op U) :
    Option (Fin (canonicalSchedule h).paddedUniv × Fin (canonicalSchedule h).paddedUniv) :=
  let P := canonicalSchedule h
  let sc := P.cap - (Dictionary.dom (castDict h s)).card
  match o with
  | .query _ => none
  | .insert u _ =>
    if (s u).isSome then none
    else
      some (P.sentinelKey ⟨sc - 1,
          (Nat.sub_le_sub_right (Nat.sub_le P.cap _) 1).trans_lt
            (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_cap) Nat.one_pos)⟩,
        P.embedReal ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩)
  | .delete u =>
    if hsome : (s u).isSome then
      let u' : Fin P.univ := ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩
      some (P.embedReal u', P.sentinelKey ⟨sc,
        Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two P.two_le_cap)
          (Finset.card_pos.mpr
            ⟨u', (Dictionary.mem_dom_iff_isSome (s := castDict h s)).mpr hsome⟩)⟩)
    else none

/-- Re-indexing along `castDict` commutes with a single-key `Function.update`. -/
theorem castDict_update (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) (u : Fin U) (val : Option ℕ) :
    castDict h (Function.update s u val) =
      Function.update (castDict h s)
        ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩ val := by
  funext a
  dsimp only [castDict]
  by_cases ha : a.val = u.val
  · have h1 : (⟨a.val, a.isLt.trans_eq (canonicalSchedule_univ h)⟩ : Fin U) = u := Fin.ext ha
    have h2 : a = ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩ := Fin.ext ha
    rw [h1, h2, Function.update_self, Function.update_self]
  · have h1 : (⟨a.val, a.isLt.trans_eq (canonicalSchedule_univ h)⟩ : Fin U) ≠ u :=
      fun he => ha (congrArg Fin.val he)
    have h2 : a ≠ ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩ :=
      fun he => ha (congrArg Fin.val he)
    rw [Function.update_of_ne h1, Function.update_of_ne h2]
    rfl

private theorem mem_canonPaddedSet_iff (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) (y : Fin (canonicalSchedule h).paddedUniv) :
    y ∈ canonPaddedSet h s ↔
      (∃ a ∈ Dictionary.dom (castDict h s), (canonicalSchedule h).embedReal a = y) ∨
      (∃ i < (canonicalSchedule h).cap - (Dictionary.dom (castDict h s)).card,
        (canonicalSchedule h).univ + i = y.val) := by
  simp only [canonPaddedSet, Finset.mem_union, Finset.mem_map, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_range]
  refine or_congr_right (exists_congr fun _ => ?_)
  exact ⟨fun ⟨hi, he⟩ => ⟨hi, congrArg Fin.val he⟩, fun ⟨hi, he⟩ => ⟨hi, Fin.ext he⟩⟩

private theorem canonPaddedSet_congr_dom (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s₁ s₂ : Dictionary.State U}
    (hdom : Dictionary.dom (castDict h s₁) = Dictionary.dom (castDict h s₂)) :
    canonPaddedSet h s₁ = canonPaddedSet h s₂ := by
  ext y
  rw [mem_canonPaddedSet_iff, mem_canonPaddedSet_iff, hdom]

/-- Whenever `opSwapKeys h s o = none`, stepping `s` by `o` leaves `canonPaddedSet` unchanged. -/
theorem canonPaddedSet_step_of_opSwapKeys_none
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : Dictionary.State U} {o : Dynamic.Op U} (hsw : opSwapKeys h s o = none) :
    canonPaddedSet h (Dynamic.step s o).1 = canonPaddedSet h s := by
  cases o with
  | query _ => rfl
  | insert u v =>
    dsimp only [opSwapKeys] at hsw
    cases hsu : s u with
    | some _ =>
      refine canonPaddedSet_congr_dom h ?_
      dsimp only [Dynamic.step]
      rw [castDict_update]
      have hsome : (s u).isSome = true := congrArg Option.isSome hsu
      exact Dictionary.dom_insert_of_isSome (s := castDict h s)
        (u := ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩) hsome v
    | none =>
      rw [ite_eq_right (Option.not_isSome_iff_eq_none.mpr hsu)] at hsw
      cases hsw
  | delete u =>
    dsimp only [opSwapKeys] at hsw
    cases hsu : s u with
    | some _ =>
      have hsome : (s u).isSome = true := congrArg Option.isSome hsu
      rw [dite_eq_left hsome] at hsw
      cases hsw
    | none =>
      refine canonPaddedSet_congr_dom h ?_
      dsimp only [Dynamic.step]
      rw [castDict_update]
      exact Dynamic.dom_delete_of_eq_none (s := castDict h s) hsu

private theorem canonPaddedSet_swap_step (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s₁ s₂ : Dictionary.State U} {u' : Fin (canonicalSchedule h).univ} {k : ℕ}
    (hk : k < (canonicalSchedule h).cap)
    (hnot : u' ∉ Dictionary.dom (castDict h s₁))
    (hdom : Dictionary.dom (castDict h s₂) = Insert.insert u' (Dictionary.dom (castDict h s₁)))
    (hsc₁ : (canonicalSchedule h).cap - (Dictionary.dom (castDict h s₁)).card = k + 1)
    (hsc₂ : (canonicalSchedule h).cap - (Dictionary.dom (castDict h s₂)).card = k) :
    (canonicalSchedule h).sentinelKey ⟨k, hk⟩ ∈ canonPaddedSet h s₁ ∧
    (canonicalSchedule h).embedReal u' ∉ canonPaddedSet h s₁ ∧
    Insert.insert ((canonicalSchedule h).embedReal u')
        ((canonPaddedSet h s₁).erase ((canonicalSchedule h).sentinelKey ⟨k, hk⟩)) =
      canonPaddedSet h s₂ := by
  refine ⟨(mem_canonPaddedSet_iff h s₁ _).mpr (Or.inr ⟨k, by omega, rfl⟩), ?_, ?_⟩
  · intro hm
    rcases (mem_canonPaddedSet_iff h s₁ _).mp hm with ⟨a, ha, he⟩ | ⟨i, -, he⟩
    · exact hnot ((canonicalSchedule h).embedReal_injective he ▸ ha)
    · have hu := u'.isLt
      dsimp only [TreeSchedule.embedReal] at he
      omega
  · ext y
    rw [Finset.mem_insert, Finset.mem_erase, mem_canonPaddedSet_iff, mem_canonPaddedSet_iff,
      hsc₁, hsc₂, hdom]
    constructor
    · rintro (rfl | ⟨hne, ⟨a, ha, he⟩ | ⟨i, hi, he⟩⟩)
      · exact Or.inl ⟨u', Finset.mem_insert_self _ _, rfl⟩
      · exact Or.inl ⟨a, Finset.mem_insert_of_mem ha, he⟩
      · refine Or.inr ⟨i, ?_, he⟩
        have hik : i ≠ k := fun h0 => hne (Fin.ext (by
          dsimp only [TreeSchedule.sentinelKey]
          omega))
        omega
    · rintro (⟨a, ha, he⟩ | ⟨i, hi, he⟩)
      · rcases Finset.mem_insert.mp ha with rfl | ha'
        · exact Or.inl he.symm
        · exact Or.inr ⟨fun hy => (canonicalSchedule h).embedReal_ne_sentinelKey a ⟨k, hk⟩
            (he.trans hy), Or.inl ⟨a, ha', he⟩⟩
      · refine Or.inr ⟨fun hy => ?_, Or.inr ⟨i, Nat.lt_succ_of_lt hi, he⟩⟩
        have hv := congrArg Fin.val hy
        dsimp only [TreeSchedule.sentinelKey] at hv
        omega

/-- For any admissible operation `o` on a state `s` with `(Dictionary.dom s).card ≤ n`, if
`opSwapKeys h s o = some (z, x)`, then `z` lies in `canonPaddedSet h s`, `x` is fresh in
`(canonPaddedSet h s).erase z`, and inserting `x` after deleting `z` yields
`canonPaddedSet h (Dynamic.step s o).1`. -/
theorem opSwapKeys_some_spec (h : ValidRegime U V n R p_min q_min p_max q_max)
    {s : Dictionary.State U} {o : Dynamic.Op U}
    {z x : Fin (canonicalSchedule h).paddedUniv}
    (hs : (Dictionary.dom s).card ≤ n) (hv : Dynamic.valid V n s o)
    (hsw : opSwapKeys h s o = some (z, x)) :
    z ∈ canonPaddedSet h s ∧
    x ∉ (canonPaddedSet h s).erase z ∧
    Insert.insert x ((canonPaddedSet h s).erase z) =
      canonPaddedSet h (Dynamic.step s o).1 := by
  have hcap := canonicalSchedule_cap h
  have hcs := card_dom_castDict h s
  cases o with
  | query _ => cases hsw
  | insert u v =>
    dsimp only [opSwapKeys] at hsw
    cases hsu : s u with
    | some _ =>
      have hsome : (s u).isSome = true := congrArg Option.isSome hsu
      rw [ite_eq_left hsome] at hsw
      cases hsw
    | none =>
      have hns := Option.not_isSome_iff_eq_none.mpr hsu
      rw [ite_eq_right hns] at hsw
      obtain ⟨hz, hx⟩ := Prod.mk.inj (Option.some.inj hsw)
      have hlt : (Dictionary.dom s).card < n := hv.1.resolve_right hns
      let u' : Fin (canonicalSchedule h).univ :=
        ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩
      have hnot : u' ∉ Dictionary.dom (castDict h s) :=
        (Dictionary.notMem_dom_iff (s := castDict h s)).mpr hsu
      have hdom : Dictionary.dom (castDict h (Function.update s u (some v))) =
          Insert.insert u' (Dictionary.dom (castDict h s)) := by
        rw [castDict_update, Dictionary.dom_insert]
      have hc' := (congrArg Finset.card hdom).trans (Finset.card_insert_of_notMem hnot)
      obtain ⟨hsk, hrk, heq⟩ := canonPaddedSet_swap_step h
        (k := (canonicalSchedule h).cap - (Dictionary.dom (castDict h s)).card - 1)
        (by omega) hnot hdom (by omega) (by omega)
      rw [← hz, ← hx]
      exact ⟨hsk, fun hm => hrk (Finset.mem_of_mem_erase hm), heq⟩
  | delete u =>
    dsimp only [opSwapKeys] at hsw
    cases hsu : s u with
    | none =>
      rw [dite_eq_right (Option.not_isSome_iff_eq_none.mpr hsu)] at hsw
      cases hsw
    | some _ =>
      have hsome : (s u).isSome = true := congrArg Option.isSome hsu
      rw [dite_eq_left hsome] at hsw
      obtain ⟨hz, hx⟩ := Prod.mk.inj (Option.some.inj hsw)
      let u' : Fin (canonicalSchedule h).univ :=
        ⟨u.val, u.isLt.trans_eq (canonicalSchedule_univ h).symm⟩
      have hmem : u' ∈ Dictionary.dom (castDict h s) :=
        (Dictionary.mem_dom_iff_isSome (s := castDict h s)).mpr hsome
      have hdel : Dictionary.dom (castDict h (Function.update s u none)) =
          (Dictionary.dom (castDict h s)).erase u' := by
        rw [castDict_update, Dynamic.dom_delete]
      have hdom := (Finset.insert_erase hmem).symm.trans (congrArg (Insert.insert u') hdel.symm)
      have hc' := (congrArg Finset.card hdel).trans (Finset.card_erase_of_mem hmem)
      have hpos : 0 < (Dictionary.dom (castDict h s)).card := Finset.card_pos.mpr ⟨u', hmem⟩
      obtain ⟨hsk, hrk, heq⟩ := canonPaddedSet_swap_step h
        (k := (canonicalSchedule h).cap - (Dictionary.dom (castDict h s)).card)
        (by omega) (fun hm => (Finset.mem_erase.mp (hdel ▸ hm)).1 rfl) hdom (by omega) rfl
      dsimp only [Dynamic.step]
      rw [← hz, ← hx, ← heq, Finset.erase_insert (fun hm => hrk (Finset.mem_of_mem_erase hm))]
      exact ⟨Finset.mem_insert_self _ _, fun hm => (Finset.mem_erase.mp hm).1 rfl,
        Finset.insert_erase hsk⟩

end Padding

/-! ## Section 2: Scheme-Independent Coupling Laws and Memory-Only Extractors -/

section Laws

open Classical in
/-- `noncomputable` minimum level `ℓ` at which `g` has a failing node seed on `S'` (using classical
decidability of `TreeSchedule.TreeState.hasBadSeedOn`), or the all-good sentinel `P.depth + 1` when
every node seed is good on `S'`. -/
@[expose] noncomputable def minBadLevel (P : TreeSchedule) (g : P.SeedAssignment)
    (S' : Finset (Fin P.paddedUniv)) : ℕ :=
  if h : ∃ ℓ, hasBadSeedOn g S' ℓ then Nat.find h else P.depth + 1

/-- `noncomputable` quadratic rehash-size weight `(P.nFloor ℓ₀) ^ 2` at the minimum failing level
`ℓ₀ := minBadLevel P g S'` when `ℓ₀ ≤ P.depth` (including `P.nFloor 0 = P.cap` at `ℓ₀ = 0`), and
`0` when `ℓ₀ > P.depth` (all node seeds good on `S'`). -/
@[expose] noncomputable def rehashSqCost (P : TreeSchedule) (g : P.SeedAssignment)
    (S' : Finset (Fin P.paddedUniv)) : ℕ :=
  let ℓ₀ := minBadLevel P g S'
  if ℓ₀ ≤ P.depth then P.nFloor ℓ₀ ^ 2 else 0

/-- The quadratic rehash-size weight never exceeds `P.cap ^ 2`. -/
theorem rehashSqCost_le_cap_sq (P : TreeSchedule) (g : P.SeedAssignment)
    (S' : Finset (Fin P.paddedUniv)) :
    rehashSqCost P g S' ≤ P.cap ^ 2 := by
  dsimp only [rehashSqCost]
  split_ifs with hℓ
  · exact Nat.pow_le_pow_left
      ((Nat.le_mul_of_pos_left _ (P.numNodes_pos _)).trans (P.numNodes_mul_nFloor_le_cap hℓ)) 2
  · exact Nat.zero_le _

/-- `noncomputable` single-step idealized full-forest seed transition law on target padded key set
`S'` from `g`, evaluating `TreeSchedule.stepIdealTrunc` at `P.depth + 1` under `P.goodSeedLaw hcr`
and projecting the resulting truncated seed table back to `P.SeedAssignment`. -/
@[expose] noncomputable def idealStepSeedLaw (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (S' : Finset (Fin P.paddedUniv)) (g : P.SeedAssignment) : PMF P.SeedAssignment :=
  Cslib.OracleComp.evalWith (P.goodSeedLaw hcr) do
    let res ← P.stepIdealTrunc (P.depth + 1) le_rfl S' (P.truncOfSeeds (P.depth + 1) g)
    pure res.seeds.toFull

/-- When every node seed of `g` is already good on `S'` (no root-cardinality bound on `S'` is
required), `idealStepSeedLaw` collapses to the point mass `PMF.pure g`. -/
theorem idealStepSeedLaw_of_allGoodSeeds {P : TreeSchedule} (hcr : P.ConcentrationReady)
    {S' : Finset (Fin P.paddedUniv)} {g : P.SeedAssignment}
    (hgood : ∀ (j : ℕ) (hj : j ≤ P.depth) (v : Fin (P.numNodes j)),
      P.IsGoodNodeSeed j (g.seed j hj v) (g.primSetAt S' j hj v)) :
    idealStepSeedLaw P hcr S' g = PMF.pure g := by
  dsimp only [idealStepSeedLaw]
  rw [TreeSchedule.stepIdealTrunc_of_allGoodSeeds hgood, pure_bind]
  dsimp only
  rw [TreeSchedule.toFull_truncOfSeeds, Cslib.OracleComp.evalWith_pure]

/-- `noncomputable` scheme-independent waiting-list transition for one padded step from `(g, we)`
on `S` to `g'` on `S'` at `key`, using the Word-RAM register-tag convention `opMode = 1` (insert)
and `opMode = 2` (delete):
* if `minBadLevel P g S' = 0`, returns `LeafSort.canonFullWait P g' S'` (global rehash);
* if `1 ≤ minBadLevel P g S' ≤ P.depth`, returns `LeafSort.stepWaitSubtreeRehash` (localized
  subtree rehash, where tags other than `1` and `2` follow `stepWaitSubtreeRehash`'s fallback);
* otherwise (all node seeds good on `S'`), returns `stepWaitNormalInsert P g we key` when
  `opMode = 1`, and `stepWaitDeleteAt` at the leaf of `key` for `opMode = 2` (and any other
  `opMode ≠ 1` tag). -/
@[expose] noncomputable def stepWaitPadded (P : TreeSchedule) (opMode : ℕ)
    (S S' : Finset (Fin P.paddedUniv)) (key : Fin P.paddedUniv)
    (g g' : P.SeedAssignment) (we : WaitEntries) : WaitEntries :=
  let ℓ₀ := minBadLevel P g S'
  if ℓ₀ = 0 then
    canonFullWait P g' S'
  else if hℓ : 1 ≤ ℓ₀ ∧ ℓ₀ ≤ P.depth then
    stepWaitSubtreeRehash P g g' S S' we opMode ℓ₀ hℓ.1 hℓ.2 key
  else if opMode = 1 then
    stepWaitNormalInsert P g we key
  else
    stepWaitDeleteAt P we P.depth (g.nodeAt P.depth le_rfl key).val
      (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl key).val

/-- `noncomputable` scheme-independent joint `(seeds, waitEntries)` transition law for a single
padded step from `sw` on `S` to `S'` at `key` with register tag `opMode`. -/
@[expose] noncomputable def stepSeedWaitLaw (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (opMode : ℕ) (S S' : Finset (Fin P.paddedUniv)) (key : Fin P.paddedUniv)
    (sw : P.SeedAssignment × WaitEntries) : PMF (P.SeedAssignment × WaitEntries) :=
  (idealStepSeedLaw P hcr S' sw.1).map fun g' =>
    (g', stepWaitPadded P opMode S S' key sw.1 g' sw.2)

/-- The seed marginal of `stepSeedWaitLaw` equals `idealStepSeedLaw`. -/
theorem stepSeedWaitLaw_map_fst (P : TreeSchedule) (hcr : P.ConcentrationReady)
    (opMode : ℕ) (S S' : Finset (Fin P.paddedUniv)) (key : Fin P.paddedUniv)
    (sw : P.SeedAssignment × WaitEntries) :
    (stepSeedWaitLaw P hcr opMode S S' key sw).map Prod.fst =
      idealStepSeedLaw P hcr S' sw.1 := by
  rw [stepSeedWaitLaw, PMF.map_comp,
    show Prod.fst ∘ (fun g' => (g', stepWaitPadded P opMode S S' key sw.1 g' sw.2)) = id from rfl,
    PMF.map_id]

/-- `noncomputable` dynamic-matching relocation round count on the leaf domain of `z` recovered
from the scheme-independent pair `sw = (seeds, waitEntries)` and padded active set `S`. -/
@[expose] noncomputable def leafRoundsOf (P : TreeSchedule)
    (scheme : DynamicMatching.Scheme (leafU P) (leafN P))
    (sw : P.SeedAssignment × WaitEntries) (S : Finset (Fin P.paddedUniv))
    (z : Fin P.paddedUniv) : ℕ :=
  DynamicMatching.rounds scheme
    (leafDomOfWaitEntries P sw.1 sw.2 S (sw.1.nodeAt P.depth le_rfl z))

variable {U V n R p_min q_min p_max q_max : ℕ}

/-- `noncomputable` scheme-independent joint `(seeds, waitEntries)` transition law for one external
dynamic dictionary operation `o` from state `s`: a point mass when `opSwapKeys h s o = none`, and
the two-step delete-then-insert composition of `stepSeedWaitLaw` (`opMode = 2` then `opMode = 1`)
when `opSwapKeys h s o = some (z, x)`. -/
@[expose] noncomputable def opSeedWaitLaw (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) (o : Dynamic.Op U)
    (sw : (canonicalSchedule h).SeedAssignment × WaitEntries) :
    PMF ((canonicalSchedule h).SeedAssignment × WaitEntries) :=
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  match opSwapKeys h s o with
  | none => PMF.pure sw
  | some (z, x) =>
    let S₀ := canonPaddedSet h s
    let S₁ := S₀.erase z
    let S₂ := Insert.insert x S₁
    (stepSeedWaitLaw P hcr 2 S₀ S₁ z sw).bind (stepSeedWaitLaw P hcr 1 S₁ S₂ x)

/-- The seed marginal of `opSeedWaitLaw` is `PMF.pure sw.1` on non-swap operations and the two-step
`idealStepSeedLaw` composition on delete-then-insert swaps. -/
theorem opSeedWaitLaw_map_fst (h : ValidRegime U V n R p_min q_min p_max q_max)
    (s : Dictionary.State U) (o : Dynamic.Op U)
    (sw : (canonicalSchedule h).SeedAssignment × WaitEntries) :
    (opSeedWaitLaw h s o sw).map Prod.fst =
      let P := canonicalSchedule h
      let hcr := canonicalSchedule_concentrationReady h
      match opSwapKeys h s o with
      | none => PMF.pure sw.1
      | some (z, x) =>
        let S₁ := (canonPaddedSet h s).erase z
        let S₂ := Insert.insert x S₁
        (idealStepSeedLaw P hcr S₁ sw.1).bind (idealStepSeedLaw P hcr S₂) := by
  dsimp only [opSeedWaitLaw]
  cases opSwapKeys h s o with
  | none => rw [PMF.pure_map]
  | some zx =>
    rcases zx with ⟨z, x⟩
    dsimp only
    rw [PMF.map_bind]
    simp only [stepSeedWaitLaw_map_fst]
    rw [← stepSeedWaitLaw_map_fst (canonicalSchedule h)
      (canonicalSchedule_concentrationReady h) 2 (canonPaddedSet h s)
      ((canonPaddedSet h s).erase z) z sw]
    rw [PMF.bind_map]
    rfl

/-- Flat backing memory of the decoded `PhysPort.core` slice inside a packed seven-port footprint
`[base, base + fullSpaceWords h w)`. -/
@[expose] def coreMemOf (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  (decodePhysStore h w base (base + fullSpaceWords h w) mem .core).mem

/-- `noncomputable` memory-only extractor reading the joint `(seeds, waitEntries)` pair from a
`base = 0` `CorePort.core` backing memory. -/
@[expose] noncomputable def obsSWMem (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w : ℕ) (mem : ℕ → ℕ) : (canonicalSchedule h).SeedAssignment × WaitEntries :=
  let P := canonicalSchedule h
  let sb := (canonicalTreeLayout h w 0).mm.streamBase
  (extractAllSeeds P 0 sb P.cap w mem, extractWaitEntries P w sb mem)

/-- `noncomputable` memory-only extractor reading the joint `(seeds, waitEntries)` pair from the
decoded `PhysPort.core` slice of a flat Word-RAM state `x` (independent of `x.regs`). -/
@[expose] noncomputable def obsSW {r : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) (x : Data r) : (canonicalSchedule h).SeedAssignment × WaitEntries :=
  obsSWMem h w (coreMemOf h w base x.mem)

/-- `obsSW` depends only on flat memory, ignoring register updates. -/
theorem obsSW_congr_mem {r : ℕ} (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base : ℕ) {x x' : Data r} (hmem : x'.mem = x.mem) :
    obsSW h w base x' = obsSW h w base x :=
  congrArg (fun m => obsSWMem h w (coreMemOf h w base m)) hmem

/-- Under `TreeMemRep` at `base = 0`, `obsSWMem` recovers `(st.seeds, waitEntriesOf P st)`. -/
theorem obsSWMem_of_treeMemRep {w padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {st : (canonicalSchedule h).TreeState} {mem : ℕ → ℕ}
    (hrep : TreeMemRep h w 0 scheme st padCard mem) :
    obsSWMem h w mem = (st.seeds, waitEntriesOf (canonicalSchedule h) st) :=
  Prod.ext (extractAllSeeds_eq_of_treeMemRep hrep) (extractWaitEntries_of_treeMemRep hrep)

end Laws

/-! ## Section 3: Shared Quiescent-State, Register-Entry, and Cost Contracts -/

/-- Quiescent `base = 0` core-memory invariant for an external dictionary state `dict` under the
always-full sentinel-padding protocol (`padCard = 1`,
`sentCount = n - (Dictionary.dom dict).card`). -/
@[expose] def CoreTreeRep {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (dict : Dictionary.State U) (mem : ℕ → ℕ) : Prop :=
  let P := canonicalSchedule h
  ∃ (st : P.TreeState) (dp : P.PaddedDict) (sl : Fin P.paddedUniv → ℕ),
    TreeMemRep h w 0 scheme st 1 mem ∧
    P.MatchesExternal dp st.sentCount (castDict h dict) ∧
    st.WellFormedPadded scheme dp sl ∧
    st.sentCount = n - (Dictionary.dom dict).card

/-- Register-entry contract on registers `0` (tag), `1` (key), and `2` (value) for
`Dynamic.Op U`. -/
@[expose] def opPhysArgMatch {U r : ℕ} (hr : 3 ≤ r) : Dynamic.Op U → (Fin r → ℕ) → Prop
  | .query u, regs =>
    regs ⟨0, Nat.lt_of_lt_of_le (by decide) hr⟩ = 0 ∧
      regs ⟨1, Nat.lt_of_lt_of_le (by decide) hr⟩ = u.val
  | .insert u v, regs =>
    regs ⟨0, Nat.lt_of_lt_of_le (by decide) hr⟩ = 1 ∧
    regs ⟨1, Nat.lt_of_lt_of_le (by decide) hr⟩ = u.val ∧
    regs ⟨2, Nat.lt_of_lt_of_le (by decide) hr⟩ = v
  | .delete u, regs =>
    regs ⟨0, Nat.lt_of_lt_of_le (by decide) hr⟩ = 2 ∧
    regs ⟨1, Nat.lt_of_lt_of_le (by decide) hr⟩ = u.val

/-- `noncomputable` parameterized per-update amortized cost bound in `ℝ≥0∞` (base `cB`,
leaf-matching rounds `cR`, and quadratic rehash `cH`), shared between the seven-port dispatcher and
its flat lowering. -/
@[expose] noncomputable def updAmortBound {U V n R p_min q_min p_max q_max : ℕ}
    (cB cR cH : ℕ) (h : ValidRegime U V n R p_min q_min p_max q_max)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (s : Dictionary.State U) (o : Dynamic.Op U)
    (sw : (canonicalSchedule h).SeedAssignment × WaitEntries) : ℝ≥0∞ :=
  let P := canonicalSchedule h
  let hcr := canonicalSchedule_concentrationReady h
  let Mq := maxLevelStepCost q_min p_max + 1
  let D := P.depth + 1
  match opSwapKeys h s o with
  | none => ((cB * Mq * D : ℕ) : ℝ≥0∞)
  | some (z, x) =>
    let S₀ := canonPaddedSet h s
    let S₁ := S₀.erase z
    let S₂ := Insert.insert x S₁
    ((cB * Mq * D : ℕ) : ℝ≥0∞) +
      ((cR * leafRoundsOf P scheme sw S₀ z : ℕ) : ℝ≥0∞) +
      ((cH * Mq : ℕ) : ℝ≥0∞) *
        ((rehashSqCost P sw.1 S₁ : ℝ≥0∞) +
          ∑' g₁, idealStepSeedLaw P hcr S₁ sw.1 g₁ * (rehashSqCost P g₁ S₂ : ℝ≥0∞))

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Dispatch

end
