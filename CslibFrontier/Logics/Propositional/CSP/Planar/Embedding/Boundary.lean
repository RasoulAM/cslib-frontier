/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.CSP.RotationSystem.Certificate
public import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive

/-!
# Checked ordered boundaries of actual CSP bodies

A structural probe star meets the listed boundary **positions** in reverse order. Its center
occupies the exterior of the gadget disk; its fixed rotation records orientation. A probe is
only certificate scaffolding: it has no relation semantics and is never a constraint in the
original-language gadget body. Repeated boundary names retain distinct probe occurrences.
Unused free ports become probe leaves. Closed components, isolated nullary constraints, and
an empty boundary remain explicit in the existing componentwise numerical checks.

The stored successor list supplies both a rotation of the probe-augmented incidence graph
and, by a bounded first-return scan, the rotation of the actual unaugmented body. Both are
checked by `CSP.verifyRotationCertificate`. No embedding oracle, geometric equivalence, or
Boolean condition on a nullary relation is built into this interface.

The boundary orientation follows [DvorakKupec2015], Section 2, printed p. 436: port order is
the reverse outer boundary order. The probe-star and executable first-return representation
are original. Fulla–Živný, arXiv:1602.06323v3, Section 2.1, use ordered incidence graphs of
positive-arity valued constraints; our unweighted decision bodies also retain nullaries.
Their constraints are indexed, matching the positional list model here. Dvořák–Kupec instead
write a set of constraint tuples; we do not deduplicate bodies or identify these source
models literally. The nullary extension and probe representation are original.
-/

public section

namespace Cslib.Complexity.CSP.OrderedBoundary

open Cslib.Logic.PL Turing.MultiTapeTM

variable {Rel V : Type} [DecidableEq V]

/-- Append one structural probe with the reversed boundary word. Old constraint/scope
positions are retained; probe arguments are separate positions even at repeated names. -/
@[expose] def probeBody (F : CSP Rel V) (ports : List V) : CSP (Option Rel) V :=
  F.map (fun c => Constraint.mk (some c.rel) c.scope) ++ [Constraint.mk none ports.reverse]

/-- Delete a suffix of darts by following successors to the first retained dart. The loop
clock is the supplied list length, never a binary entry or vertex label. Invalid tables
have total fallback zero; acceptance is checked separately. Compiled execution uses
`restrictPrefixImpl` via `@[csimp]`, resolving deleted indices in linear time. -/
@[expose] def restrictPrefix (darts : ℕ) (c : Graph.RotationCertificate) :
    Graph.RotationCertificate :=
  ⟨(List.range darts).map fun i =>
    (((List.range c.successor.length).map fun k =>
      PermutationTable.walk c.successor (k + 1) i).find?
        (fun j => decide (j < darts))).getD 0⟩

private def findRet (s : List ℕ) (darts : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, cur => if cur < darts then cur else findRet s darts k (s.getD cur 0)

private def fillDeleted (darts val : ℕ) : List ℕ → Array ℕ → Array ℕ
  | [], memo => memo
  | cur :: rest, memo =>
    let idx := cur - darts
    let memo' := if h : idx < memo.size then memo.set idx val else memo
    fillDeleted darts val rest memo'

private def resolveFrom (succ : Array ℕ) (darts : ℕ) :
    ℕ → ℕ → Array ℕ → List ℕ → Array ℕ
  | 0, _, memo, path => fillDeleted darts 2 path memo
  | fuel + 1, cur, memo, path =>
    if cur < darts then
      fillDeleted darts (cur + 2) path memo
    else if hlt : cur < succ.size then
      let idx := cur - darts
      if hidx : idx < memo.size then
        let st := memo[idx]
        if st == 0 then
          resolveFrom succ darts fuel succ[cur] (memo.set idx 1) (cur :: path)
        else if st == 1 then
          fillDeleted darts 2 path memo
        else
          fillDeleted darts st path memo
      else
        fillDeleted darts 2 path memo
    else
      fillDeleted darts 2 path memo

private def buildPrefixList (succ : Array ℕ) (darts : ℕ) :
    ℕ → Array ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | i + 1, memo, acc =>
    let y := succ.getD i 0
    if y < darts then
      buildPrefixList succ darts i memo (y :: acc)
    else if h : y - darts < memo.size then
      let st := memo[y - darts]
      if st == 0 then
        let memo' := resolveFrom succ darts (memo.size + 1) y memo []
        buildPrefixList succ darts i memo' ((memo'.getD (y - darts) 2 - 2) :: acc)
      else
        buildPrefixList succ darts i memo ((st - 2) :: acc)
    else
      buildPrefixList succ darts i memo (0 :: acc)

/-- Linear-time compiled implementation of `restrictPrefix`. Materializes `c.successor` into an
array, lazily memoizes each reachable deleted index at most once via tail-recursive path tracing
with cycle detection, and builds the restricted successor list in a single tail-recursive pass. -/
def restrictPrefixImpl (darts : ℕ) (c : Graph.RotationCertificate) :
    Graph.RotationCertificate :=
  if darts == 0 then
    ⟨[]⟩
  else
    let succ := c.successor.toArray
    let memo := if darts < succ.size then Array.replicate (succ.size - darts) 0 else #[]
    ⟨buildPrefixList succ darts darts memo []⟩

private def MemoInv (succ : Array ℕ) (darts cur : ℕ) (memo : Array ℕ) (path : List ℕ) : Prop :=
  memo.size = succ.size - darts ∧
    (∀ j (hj : j < memo.size), memo[j] = 1 → darts + j ∈ path) ∧
    (∀ j (hj : j < memo.size), 2 ≤ memo[j] →
      memo[j] = findRet succ.toList darts succ.size (darts + j) + 2) ∧
    ∀ u ∈ path, ∃ p > 0, PermutationTable.walk succ.toList p u = cur ∧
      ∀ t < p, darts ≤ PermutationTable.walk succ.toList t u

private def Resolved (succ : Array ℕ) (darts : ℕ) (memo : Array ℕ) : Prop :=
  memo.size = succ.size - darts ∧
    (∀ j (hj : j < memo.size), memo[j] ≠ 1) ∧
    ∀ j (hj : j < memo.size), 2 ≤ memo[j] →
      memo[j] = findRet succ.toList darts succ.size (darts + j) + 2

private theorem findRet_eq_find? (s : List ℕ) (darts k cur : ℕ) :
    (((List.range k).map fun j => PermutationTable.walk s j cur).find?
      (fun v => decide (v < darts))).getD 0 = findRet s darts k cur := by
  induction k generalizing cur with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, findRet]
    have hstep : ((fun j => PermutationTable.walk s j cur) ∘ Nat.succ) =
        fun j => PermutationTable.walk s j (s.getD cur 0) :=
      funext fun j => Function.iterate_succ_apply (fun x => s.getD x 0) j cur
    rw [hstep, PermutationTable.walk, Function.iterate_zero_apply]
    by_cases h : cur < darts
    · simp only [List.find?_cons, h, decide_true, Option.getD_some, ↓reduceIte]
    · simp only [List.find?_cons, h, decide_false, ↓reduceIte, ih]

private theorem findRet_eq_zero_of_forall_ge (s : List ℕ) (darts k u : ℕ)
    (h : ∀ t, darts ≤ PermutationTable.walk s t u) :
    findRet s darts k u = 0 := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have h0 : ¬ u < darts := Nat.not_lt.mpr (h 0)
    simp only [findRet, h0, ↓reduceIte]
    exact ih (s.getD u 0) fun t => by
      simpa only [PermutationTable.walk, Function.iterate_succ_apply] using h (t + 1)

private theorem findRet_succ_ne_imp (s : List ℕ) (darts k u : ℕ)
    (hne : findRet s darts (k + 1) u ≠ findRet s darts k u) :
    (∀ t < k, darts ≤ PermutationTable.walk s t u) ∧
      0 < PermutationTable.walk s k u ∧ PermutationTable.walk s k u < darts := by
  induction k generalizing u with
  | zero =>
    dsimp only [findRet] at hne
    split_ifs at hne with h
    · exact ⟨fun _ ht => absurd ht (Nat.not_lt_zero _), Nat.pos_of_ne_zero hne, h⟩
    · exact absurd rfl hne
  | succ k ih =>
    by_cases h : u < darts
    · simp only [findRet, h, ↓reduceIte, ne_eq, not_true_eq_false] at hne
    · obtain ⟨hge, hpos, hlt⟩ := ih (s.getD u 0) (by simpa only [findRet, h, ↓reduceIte] using hne)
      have hw (m) : PermutationTable.walk s (m + 1) u = PermutationTable.walk s m (s.getD u 0) :=
        Function.iterate_succ_apply (fun x => s.getD x 0) m u
      exact ⟨(fun | 0, _ => Nat.le_of_not_lt h | t + 1, ht => hw t ▸ hge t (by omega)),
        hw k ▸ hpos, hw k ▸ hlt⟩

private theorem findRet_eq_step (s : List ℕ) (darts u : ℕ) (hu : darts ≤ u) :
    findRet s darts s.length u = findRet s darts s.length (s.getD u 0) := by
  have h1 : findRet s darts (s.length + 1) u = findRet s darts s.length (s.getD u 0) := by
    simp only [findRet, Nat.not_lt.mpr hu, ↓reduceIte]
  rw [← h1]
  by_contra hne
  obtain ⟨hge, hw0, hlt⟩ := findRet_succ_ne_imp s darts s.length u (Ne.symm hne)
  have hlt_n : ∀ t < s.length, PermutationTable.walk s t u < s.length := by
    intro t ht
    by_contra hge_n
    have hnxt : PermutationTable.walk s (t + 1) u = 0 := by
      rw [PermutationTable.walk, Function.iterate_succ_apply', List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (Nat.le_of_not_lt hge_n : s.length ≤ (fun i => s.getD i 0)^[t] u)]
      rfl
    by_cases hts : t + 1 < s.length
    · have := hge (t + 1) hts
      omega
    · rw [show t + 1 = s.length by omega] at hnxt
      omega
  have hnpos : 0 < s.length := by
    by_contra h0
    have hs0 : s.length = 0 := Nat.eq_zero_of_not_pos h0
    rw [hs0, PermutationTable.walk, Function.iterate_zero_apply] at hlt
    omega
  have hcard : (Finset.Ico darts s.length).card < (Finset.range s.length).card := by
    simp only [Nat.card_Ico, Finset.card_range]
    omega
  have hmaps : Set.MapsTo (fun t => PermutationTable.walk s t u)
      ↑(Finset.range s.length) ↑(Finset.Ico darts s.length) := fun t ht =>
    Finset.mem_coe.mpr (Finset.mem_Ico.mpr
      ⟨hge t (Finset.mem_range.mp ht), hlt_n t (Finset.mem_range.mp ht)⟩)
  obtain ⟨a, ha, b, hb, hab, hweq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  have hcontra : ∀ x y, x < y → y < s.length →
      PermutationTable.walk s x u = PermutationTable.walk s y u → False := by
    intro x y hxy hylt hxyeq
    have hper : Function.IsPeriodicPt (fun z => s.getD z 0) (y - x)
        ((fun z => s.getD z 0)^[x] u) := by
      change (fun z => s.getD z 0)^[y - x] ((fun z => s.getD z 0)^[x] u) = _
      rw [← Function.iterate_add_apply, show y - x + x = y by omega]
      exact hxyeq.symm
    have hred : PermutationTable.walk s s.length u =
        PermutationTable.walk s ((s.length - x) % (y - x) + x) u := by
      unfold PermutationTable.walk
      conv_lhs => rw [show s.length = (s.length - x) + x by omega]
      rw [Function.iterate_add_apply, ← hper.iterate_mod_apply (s.length - x),
        ← Function.iterate_add_apply]
    have := Nat.mod_lt (s.length - x) (Nat.sub_pos_of_lt hxy)
    have := hge _ (show (s.length - x) % (y - x) + x < s.length by omega)
    omega
  rcases lt_or_gt_of_ne hab with hltab | hgtab
  · exact hcontra a b hltab (Finset.mem_range.mp hb) hweq
  · exact hcontra b a hgtab (Finset.mem_range.mp ha) hweq.symm

private theorem findRet_eq_zero_of_ge_length (s : List ℕ) (darts u : ℕ)
    (hu : darts ≤ u) (hge : s.length ≤ u) :
    findRet s darts s.length u = 0 := by
  rw [findRet_eq_step s darts u hu, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge,
    Option.getD_none]
  cases hn : s.length with
  | zero => rfl
  | succ n =>
    by_cases hd0 : 0 < darts
    · simp only [findRet, hd0, ↓reduceIte]
    · have hdz : darts = 0 := Nat.eq_zero_of_not_pos hd0
      subst hdz
      exact findRet_eq_zero_of_forall_ge s 0 (n + 1) 0 fun _ => Nat.zero_le _

private theorem findRet_eq_of_walk_ge (s : List ℕ) (darts p u : ℕ)
    (h : ∀ t < p, darts ≤ PermutationTable.walk s t u) :
    findRet s darts s.length u =
      findRet s darts s.length (PermutationTable.walk s p u) := by
  induction p generalizing u with
  | zero => rfl
  | succ p ih =>
    rw [findRet_eq_step s darts u (h 0 (Nat.zero_lt_succ p)),
      PermutationTable.walk, Function.iterate_succ_apply]
    exact ih (s.getD u 0) fun t ht => by
      simpa only [PermutationTable.walk, Function.iterate_succ_apply] using
        h (t + 1) (Nat.succ_lt_succ ht)

private theorem fillDeleted_spec (darts val : ℕ) (path : List ℕ) (memo : Array ℕ) :
    ∃ hsz : (fillDeleted darts val path memo).size = memo.size,
      ∀ j (hj : j < (fillDeleted darts val path memo).size),
        (fillDeleted darts val path memo)[j] =
          if ∃ u ∈ path, u - darts = j then val else memo[j]'(hsz ▸ hj) := by
  induction path generalizing memo with
  | nil =>
    exact ⟨rfl, fun _ _ => by simp only [fillDeleted, List.not_mem_nil, false_and, exists_false,
      ↓reduceIte]⟩
  | cons cur rest ih =>
    dsimp only [fillDeleted]
    set memo' := if h : cur - darts < memo.size then memo.set (cur - darts) val else memo
    have hsize' : memo'.size = memo.size := by
      dsimp only [memo']
      split <;> simp only [Array.size_set]
    obtain ⟨hsz, hget⟩ := ih memo'
    refine ⟨hsz.trans hsize', fun j hj => ?_⟩
    have hj' : j < (fillDeleted darts val rest memo').size := hj
    rw [hget j hj']
    by_cases hrest : ∃ u ∈ rest, u - darts = j
    · obtain ⟨u, hu, heq⟩ := hrest
      have hcons : ∃ w ∈ cur :: rest, w - darts = j := ⟨u, List.mem_cons_of_mem cur hu, heq⟩
      have hrest' : ∃ w ∈ rest, w - darts = j := ⟨u, hu, heq⟩
      simp only [hrest', hcons, ↓reduceIte]
    · simp only [hrest, ↓reduceIte]
      by_cases hcur : cur - darts = j
      · have hcur_lt : cur - darts < memo.size := by omega
        have hcons : ∃ u ∈ cur :: rest, u - darts = j := ⟨cur, List.mem_cons_self, hcur⟩
        simp only [hcons, ↓reduceIte, memo', hcur_lt, ↓reduceDIte]
        simpa only [hcur] using Array.getElem_set_self hcur_lt (v := val)
      · have hnot : ¬ ∃ u ∈ cur :: rest, u - darts = j := by
          rintro ⟨u, hu, heq⟩
          rcases List.mem_cons.mp hu with rfl | hmem
          · exact hcur heq
          · exact hrest ⟨u, hmem, heq⟩
        simp only [hnot, ↓reduceIte, memo']
        split
        · exact Array.getElem_set_ne _ _ hcur
        · rfl

private theorem fillDeleted_resolve (succ : Array ℕ) (darts cur val : ℕ) (memo : Array ℕ)
    (path : List ℕ)
    (hval : 0 < memo.size → val = findRet succ.toList darts succ.size cur + 2)
    (hinv : MemoInv succ darts cur memo path) :
    let out := fillDeleted darts val path memo
    Resolved succ darts out ∧
      (∀ u ∈ path, ∀ (hidx : u - darts < out.size), 2 ≤ out[u - darts]) ∧
      (∀ j (hj : j < memo.size), 2 ≤ memo[j] →
        2 ≤ out[j]'((fillDeleted_spec darts val path memo).1.symm ▸ hj)) := by
  obtain ⟨hsize, hvis, hres, hpath⟩ := hinv
  obtain ⟨hsz, hget⟩ := fillDeleted_spec darts val path memo
  refine ⟨⟨hsz.trans hsize, ?_, ?_⟩, ?_, ?_⟩
  · intro j hj
    have hv := hval (by omega)
    rw [hget j hj]
    split_ifs with hex
    · omega
    · exact fun h1 => hex ⟨darts + j, hvis j (hsz ▸ hj) h1, Nat.add_sub_cancel_left darts j⟩
  · intro j hj hge2
    have hv := hval (by omega)
    rw [hget j hj] at hge2 ⊢
    split_ifs at hge2 ⊢ with hex
    · obtain ⟨u, hu, heq⟩ := hex
      obtain ⟨p, hp, hwalk, hge⟩ := hpath u hu
      have hdu : darts ≤ u := hge 0 hp
      have hfr := findRet_eq_of_walk_ge succ.toList darts p u hge
      rw [Array.length_toList, hwalk] at hfr
      rw [hv, show darts + j = u by omega, hfr]
    · exact hres j (hsz ▸ hj) hge2
  · intro u hu hidx
    have hv := hval (by omega)
    have hex : ∃ w ∈ path, w - darts = u - darts := ⟨u, hu, rfl⟩
    rw [hget (u - darts) hidx]
    simp only [hex, ↓reduceIte]
    omega
  · intro j hj hge2
    have hv := hval (by omega)
    rw [hget j (hsz.symm ▸ hj)]
    split_ifs <;> omega

private theorem resolveFrom_spec (succ : Array ℕ) (darts fuel cur : ℕ) (memo : Array ℕ)
    (path : List ℕ)
    (hinv : MemoInv succ darts cur memo path)
    (hfuel : memo.count 0 < fuel) :
    let out := resolveFrom succ darts fuel cur memo path
    Resolved succ darts out ∧
      (∀ u ∈ path, ∀ (hidx : u - darts < out.size), 2 ≤ out[u - darts]) ∧
      (darts ≤ cur → ∀ (hidx : cur - darts < out.size), 2 ≤ out[cur - darts]) := by
  induction fuel generalizing cur memo path with
  | zero => exact absurd hfuel (Nat.not_lt_zero _)
  | succ fuel ih =>
    dsimp only [resolveFrom]
    split_ifs with hlt_d hlt_s hidx hst0 hst1
    · obtain ⟨hr, hp, _⟩ := fillDeleted_resolve succ darts cur (cur + 2) memo path (fun hpos => by
        cases hn : succ.size with
        | zero => grind [hinv.1]
        | succ _ => simp only [findRet, hlt_d, ↓reduceIte]) hinv
      exact ⟨hr, hp, fun hge => absurd hlt_d (Nat.not_lt.mpr hge)⟩
    · have hcnt : (memo.set (cur - darts) 1).count 0 < fuel := by
        have := Array.boole_getElem_le_count (xs := memo) (i := cur - darts) (a := 0) hidx
        have := Array.count_set (xs := memo) (i := cur - darts) (a := 1) (b := 0) hidx
        grind
      have hstep : succ.toList.getD cur 0 = succ[cur] := by
        simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList,
          Array.getElem?_eq_getElem hlt_s, Option.getD_some]
      have hinv' : MemoInv succ darts succ[cur] (memo.set (cur - darts) 1) (cur :: path) := by
        refine ⟨by rw [Array.size_set, hinv.1], fun j hj h1 => by grind [hinv.2.1],
          fun j hj h2 => by grind [hinv.2.2.1], fun u hu => ?_⟩
        rcases List.mem_cons.mp hu with rfl | hmem
        · exact ⟨1, Nat.one_pos, hstep, fun t ht =>
            (Nat.lt_one_iff.mp ht).symm ▸ Nat.le_of_not_lt hlt_d⟩
        · obtain ⟨p, hp, hwk, hge⟩ := hinv.2.2.2 u hmem
          exact ⟨p + 1, Nat.succ_pos p, by
            rw [PermutationTable.walk, Function.iterate_succ_apply',
              ← PermutationTable.walk, hwk, hstep],
            fun t ht => if htp : t < p then hge t htp else
              (show t = p by omega) ▸ hwk.symm ▸ Nat.le_of_not_lt hlt_d⟩
      obtain ⟨hr, hp, _⟩ := ih succ[cur] (memo.set (cur - darts) 1) (cur :: path) hinv' hcnt
      exact ⟨hr, fun u hu hiu => hp u (List.mem_cons_of_mem cur hu) hiu,
        fun _ hic => hp cur List.mem_cons_self hic⟩
    · have hcur_mem : cur ∈ path := (show darts + (cur - darts) = cur by omega) ▸
        hinv.2.1 (cur - darts) hidx (beq_iff_eq.mp hst1)
      obtain ⟨p, hp, hwk, hge⟩ := hinv.2.2.2 cur hcur_mem
      have hfr := findRet_eq_zero_of_forall_ge succ.toList darts succ.size cur fun t => by
        rw [PermutationTable.walk, ← Function.IsPeriodicPt.iterate_mod_apply hwk t]
        exact hge (t % p) (Nat.mod_lt t hp)
      obtain ⟨hr, hp, _⟩ := fillDeleted_resolve succ darts cur 2 memo path (fun _ => hfr ▸ rfl) hinv
      exact ⟨hr, hp, fun _ hic => hp cur hcur_mem hic⟩
    · have hge2 : 2 ≤ memo[cur - darts] := by grind
      have hval := (show darts + (cur - darts) = cur by omega) ▸ hinv.2.2.1 (cur - darts) hidx hge2
      obtain ⟨hr, hp, hpres⟩ := fillDeleted_resolve succ darts cur _ memo path (fun _ => hval) hinv
      exact ⟨hr, hp, fun _ _ => hpres (cur - darts) hidx hge2⟩
    · grind [hinv.1]
    · have hfr := findRet_eq_zero_of_ge_length succ.toList darts cur (by omega) (by grind)
      obtain ⟨hr, hp, _⟩ := fillDeleted_resolve succ darts cur 2 memo path
        (fun _ => by simpa only [Array.length_toList] using congrArg (· + 2) hfr.symm) hinv
      exact ⟨hr, hp, fun _ _ => by grind [hr.1]⟩

private theorem buildPrefixList_eq (succ : Array ℕ) (darts i : ℕ) (memo : Array ℕ)
    (acc : List ℕ) (hres : Resolved succ darts memo) :
    buildPrefixList succ darts i memo acc =
      ((List.range i).map fun idx =>
        findRet succ.toList darts succ.size (succ.toList.getD idx 0)) ++ acc := by
  induction i generalizing memo acc with
  | zero => simp only [buildPrefixList, List.range_zero, List.map_nil, List.nil_append]
  | succ i ih =>
    dsimp only [buildPrefixList]
    rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD,
      List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
      List.singleton_append]
    set y := succ.toList.getD i 0
    split_ifs with hyd hidx h0
    · rw [ih memo _ hres]
      congr 2
      cases hn : succ.size with
      | zero => simp only [y, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (show succ.toList.length ≤ i from by grind),
          Option.getD_none, findRet]
      | succ _ => simp only [findRet, hyd, ↓reduceIte]
    · obtain ⟨hr', _, hcur⟩ := resolveFrom_spec succ darts (memo.size + 1) y memo []
        ⟨hres.1, fun j hj h1 => absurd h1 (hres.2.1 j hj), hres.2.2, fun _ hu => nomatch hu⟩
        (Nat.lt_succ_of_le Array.count_le_size)
      have hidx' : y - darts < (resolveFrom succ darts (memo.size + 1) y memo []).size := by
        grind [hr'.1, hres.1]
      rw [ih _ _ hr', Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hidx',
        Option.getD_some, hr'.2.2 (y - darts) hidx' (hcur (by omega) hidx'),
        show darts + (y - darts) = y by omega, Nat.add_sub_cancel]
    · rw [ih memo _ hres, hres.2.2 (y - darts) hidx (by grind [hres.2.1]),
        show darts + (y - darts) = y by omega, Nat.add_sub_cancel]
    · rw [ih memo _ hres]
      congr 2
      have hfz := findRet_eq_zero_of_ge_length succ.toList darts y (by omega) (by grind [hres.1])
      simpa only [Array.length_toList] using hfz.symm

/-- Proved compiler replacement of `restrictPrefix` by `restrictPrefixImpl`. -/
@[csimp] theorem restrictPrefix_eq_restrictPrefixImpl :
    @restrictPrefix = @restrictPrefixImpl := by
  funext darts c
  unfold restrictPrefix restrictPrefixImpl
  by_cases hd0 : darts = 0
  · subst hd0
    simp only [beq_self_eq_true, ↓reduceIte, List.range_zero, List.map_nil]
  · simp only [beq_iff_eq, hd0, ↓reduceIte]
    congr 1
    set succ := c.successor.toArray
    have hres : Resolved succ darts (if darts < succ.size then
        Array.replicate (succ.size - darts) 0 else #[]) := by
      split_ifs with hds
      · exact ⟨Array.size_replicate, fun _ _ => by grind, fun _ _ _ => by grind⟩
      · exact ⟨by grind, fun _ _ => by grind, fun _ _ _ => by grind⟩
    rw [buildPrefixList_eq succ darts darts _ [] hres, List.append_nil]
    refine List.map_congr_left fun i _ => ?_
    have hwalk : (fun k => PermutationTable.walk c.successor (k + 1) i) =
        fun k => PermutationTable.walk c.successor k (c.successor.getD i 0) :=
      funext fun k => Function.iterate_succ_apply (fun x => c.successor.getD x 0) k i
    rw [hwalk, findRet_eq_find?, List.toList_toArray, List.size_toArray]

private example : (restrictPrefixImpl 0 ⟨[]⟩).successor = [] := by decide +kernel
private example : (restrictPrefixImpl 0 ⟨[1, 2, 0]⟩).successor = [] := by decide +kernel
private example : (restrictPrefixImpl 3 ⟨[]⟩).successor = [0, 0, 0] := by decide +kernel
private example : (restrictPrefixImpl 4 ⟨[1, 2, 3, 0]⟩).successor = [1, 2, 3, 0] := by
  decide +kernel
private example : (restrictPrefixImpl 2 ⟨[2, 3, 1, 0]⟩).successor = [1, 0] := by decide +kernel
private example : (restrictPrefix 2 ⟨[2, 3, 1, 0]⟩).successor = [1, 0] := by decide +kernel
private example : (restrictPrefixImpl 5 ⟨[10, 3]⟩).successor = [0, 3, 0, 0, 0] := by
  decide +kernel
private example : (restrictPrefixImpl 2 ⟨[2, 3, 3, 2]⟩).successor = [0, 0] := by decide +kernel
private example : (restrictPrefix 2 ⟨[2, 3, 3, 2]⟩).successor = [0, 0] := by decide +kernel
private example : (restrictPrefixImpl 2 ⟨[2, 2, 3, 99]⟩).successor = [0, 0] := by decide +kernel
private example : (restrictPrefixImpl 3 ⟨[3, 4, 3, 4, 2]⟩).successor = [2, 2, 2] := by
  decide +kernel
private example : (restrictPrefix 3 ⟨[3, 4, 3, 4, 2]⟩).successor = [2, 2, 2] := by decide +kernel

/-- Every retained successor is below the requested prefix, even on malformed tables.
At zero darts the successor list is empty; no positivity hypothesis is required. -/
theorem entries_restrictPrefix_lt (darts : ℕ) (c : Graph.RotationCertificate) :
    ∀ v ∈ (restrictPrefix darts c).successor, v < darts := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
  cases hfind : ((List.range c.successor.length).map fun k =>
      PermutationTable.walk c.successor (k + 1) i).find? (fun j => decide (j < darts)) with
  | none => exact Nat.zero_lt_of_lt (List.mem_range.mp hi)
  | some j => simpa only [Option.getD_some, decide_eq_true_eq] using List.find?_some hfind

/-- The canonical body restriction retains exactly its original number of indexed darts. -/
theorem length_restrictPrefix (darts : ℕ) (c : Graph.RotationCertificate) :
    (restrictPrefix darts c).successor.length = darts := by
  simp [restrictPrefix]

/-- Restrict an augmented table to the actual original-body incidence darts. Probe edges
are appended after all original occurrences, independently of variable-name enumeration. -/
@[expose] def bodyCertificate (F : CSP Rel V) (c : Graph.RotationCertificate) :
    Graph.RotationCertificate :=
  restrictPrefix (2 * F.occurrences.length) c

/-- Check the same finite table as an ordered probe rotation and check its canonical
restriction as an ordered rotation of the actual body. Each check uses componentwise
numerical genus zero, including the isolated-point convention. -/
@[expose] def verify (F : CSP Rel V) (ports : List V)
    (c : Graph.RotationCertificate) : Bool :=
  verifyRotationCertificate F (bodyCertificate F c) &&
    verifyRotationCertificate (probeBody F ports) c

/-- A single finite table with checked boundary and actual-body rotations. -/
structure Witness (F : CSP Rel V) (ports : List V) where
  /-- Successors on actual body darts followed by probe darts. -/
  certificate : Graph.RotationCertificate
  /-- Both the original body and augmented boundary checks succeed. -/
  accepted : verify F ports certificate = true

/-- Exact split of the two executed checks. -/
theorem verify_eq_true_iff (F : CSP Rel V) (ports : List V)
    (c : Graph.RotationCertificate) : verify F ports c = true ↔
      verifyRotationCertificate F (bodyCertificate F c) = true ∧
        verifyRotationCertificate (probeBody F ports) c = true :=
  by simp only [verify, Bool.and_eq_true]

/-- The witness supplies an accepted certificate for the literal gadget body. -/
theorem Witness.body_accepted {F : CSP Rel V} {ports : List V} (w : Witness F ports) :
    verifyRotationCertificate F (bodyCertificate F w.certificate) = true :=
  ((verify_eq_true_iff _ _ _).mp w.accepted).1

/-- The augmented rotation is checked with the literal reversed probe scope. -/
theorem Witness.probe_accepted {F : CSP Rel V} {ports : List V} (w : Witness F ports) :
    verifyRotationCertificate (probeBody F ports) w.certificate = true :=
  ((verify_eq_true_iff _ _ _).mp w.accepted).2

/-- The actual unaugmented incidence graph has an ordered componentwise numerical
sphere rotation, internally extracted from this witness's concrete successor list. -/
theorem Witness.body_realization {F : CSP Rel V} {ports : List V} (w : Witness F ports) :
    ∃ r : Graph.RotationSystem (incidenceGraph F),
      r.NumericalGenusZero ∧ RespectsArgumentOrder r := by
  obtain ⟨h, hg, ho⟩ := (verifyRotationCertificate_eq_true_iff _ _).mp w.body_accepted
  exact ⟨Graph.RotationCertificate.decode _ _ h, hg, ho⟩

/-- The structural exterior probe also supplies an actual ordered numerical rotation. -/
theorem Witness.probe_realization {F : CSP Rel V} {ports : List V} (w : Witness F ports) :
    ∃ r : Graph.RotationSystem (incidenceGraph (probeBody F ports)),
      r.NumericalGenusZero ∧ RespectsArgumentOrder r := by
  obtain ⟨h, hg, ho⟩ := (verifyRotationCertificate_eq_true_iff _ _).mp w.probe_accepted
  exact ⟨Graph.RotationCertificate.decode _ _ h, hg, ho⟩

/-- An ordered gadget boundary uses all its actual free labels in index order, including
unused labels. Existential labels and the actual body are those of `PPGadget` itself. -/
abbrev GadgetWitness {arity : Rel → ℕ} {sem : Rel → List Bool → Bool}
    {n : ℕ} {R : Set (Fin n → Bool)} (g : CSP.PPGadget arity sem R) :=
  Witness g.body (List.ofFn Sum.inl)

end Cslib.Complexity.CSP.OrderedBoundary
