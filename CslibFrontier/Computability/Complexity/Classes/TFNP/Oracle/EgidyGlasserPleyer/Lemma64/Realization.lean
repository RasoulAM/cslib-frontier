/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP.Oracle.EgidyGlasserPleyer.Assurance
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Realizing agreeing assurances

The proof of Lemma 64 of Egidy, Glaßer and Pleyer [EgidyGlasserPleyer2026] picks, for every word
`q` of a small set `Q`, an assurance `τ_q ∈ D^w_ϱ(q)`, such that the `τ_q` pairwise agree. Claim 80
and the proof of Claim 71 then build a valid extension of the safe triple `(w, ϱ, Δ)` that extends
every `τ_q`. This module proves that step, and the facts about assurances and search spaces it
uses.

## Main results

* `Cslib.Complexity.EgidyGlasserPleyer.exists_mem_searchSpace_notMem`: fewer than `2 ^ l(d)` words
  miss some word of the search space `S_d`.
* `Cslib.Complexity.EgidyGlasserPleyer.Triple.Valid.encodesAt_of_eqOn_assurance`: an oracle that
  agrees with an assurance on the words up to a required codeword `v` of its domain answers `v`
  truthfully (V1d). This is the argument for V1 in the proof of Claim 80.
* `Cslib.Complexity.EgidyGlasserPleyer.Triple.Safe.exists_mem_assurances_eq_false`: a word
  `u ∉ dom w` outside `R_ϱ` has an assurance defined only at `u`, answering *no* (Claims 34, 45, 51
  and 54, as used in Claim 72).
* `Cslib.Complexity.EgidyGlasserPleyer.Triple.Safe.exists_extends_of_agree`: Claim 80, repeated as
  in the proof of Claim 71, for a partial oracle `T` with the properties of the union of agreeing
  assurances.
* `Cslib.Complexity.EgidyGlasserPleyer.Triple.Safe.exists_extends_of_pairwise`: pairwise agreeing
  assurances `τ_q`, defined on fewer than `2 ^ l(‖w‖)` words in total, are all extended by one
  valid extension of a safe triple.

## References

* [F. Egidy, C. Glaßer, L. Pleyer, *Relativization Barrier for the Q versus Q′ Question*,
  arXiv:2612.11447v1][EgidyGlasserPleyer2026]
-/

public section

namespace Cslib.Complexity.EgidyGlasserPleyer

open OracleComp PartialOracle

/-! ### Search spaces -/

/-- `l(n) = min(n, ⌈log₂ n⌉²)` is monotone. -/
theorem solutionLength_mono : Monotone solutionLength := fun _ _ h =>
  min_le_min h (Nat.pow_le_pow_left (Nat.clog_mono_right 2 h) 2)

/-- A set of fewer than `2 ^ l(d)` words misses some word of the search space `S_d`, which has
`2 ^ l(d)` words. -/
theorem exists_mem_searchSpace_notMem {d : ℕ} (F : Finset (List Bool))
    (hF : F.card < 2 ^ solutionLength d) : ∃ u ∈ searchSpace d, u ∉ F := by
  classical
  let f (v : List.Vector Bool (solutionLength d)) : List Bool :=
    v.toList ++ List.replicate (d - solutionLength d) false
  have hinj : Function.Injective f := fun _ _ h =>
    List.Vector.toList_injective (List.append_cancel_right h)
  have hcard : (Finset.univ.image f).card = 2 ^ solutionLength d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, card_vector, Fintype.card_bool]
  obtain ⟨u, hu, huF⟩ := Finset.exists_mem_notMem_of_card_lt_card (hcard ▸ hF)
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  exact ⟨_, ⟨v.toList, v.toList_length, rfl⟩, huF⟩

/-- A length in `(s_k + 1, s_{k+1})` is neither a stage nor a search length. -/
theorem notMem_stages_union_searchLengths {k n : ℕ} (h₁ : stage k + 1 < n)
    (h₂ : n < stage (k + 1)) : n ∉ stages ∪ searchLengths := by
  rintro (hn | hn)
  · exact h₂.ne (eq_stage_of_mem_stages hn (by omega) h₂.le)
  · exact h₁.ne' (eq_of_mem_searchLengths hn (by omega) h₂.le)

/-- Every length is at most a stage. -/
theorem le_stage (n : ℕ) : n ≤ stage n :=
  (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right one_lt_two Nat.lt_two_pow_self)).le

/-! ### Assurances -/

namespace Triple

variable {t : Triple}

/-- **V1 for an oracle agreeing with an assurance** [EgidyGlasserPleyer2026, proof of Claim 80]:
let `τ ∈ D^w_ϱ(q)` and let `v ∈ dom τ` be a required codeword. An oracle `w''` that agrees with `τ`
on the words of `dom τ` up to the length of `v` answers `v` by a first bit of an accepting path:
the path that `τ` selects for `v` queries only words of `dom τ` shorter than `v`. -/
theorem Valid.encodesAt_of_eqOn_assurance (ht : t.Valid) {q v : List Bool} {τ w'' : PartialOracle}
    (hτ : τ ∈ assurances t q) (hv : v ∈ τ.dom) (hR : v ∈ requiredCodewords t.rho)
    (heq : ∀ x ∈ τ.dom, x.length ≤ v.length → w'' x = τ x) : EncodesAt w'' v := by
  obtain ⟨ŵ, -, -, -, p, hdom, hτŵ⟩ := ht.exists_of_mem_assurances hτ
  have hvŵ : v ∈ ŵ.dom := by
    have := hτŵ hv
    simp only [mem_dom] at hv ⊢
    rwa [← this]
  intro j u hvc b hb
  subst hvc
  have hadj : ∀ x ∈ p.adj (code j u), x ∈ τ.dom := fun x hx => by
    have hv' : code j u ∈ p.reach q := by rw [← Finset.mem_coe, ← hdom]; exact hv
    rw [hdom, Finset.mem_coe]
    exact p.mem_reach.2 ((p.mem_reach.1 hv').tail hx)
  have hpath := p.mem_acceptingPaths hR hvŵ
  refine ⟨p.path (code j u), ⟨hpath.1, ?_⟩, ?_⟩
  · rw [(interpret_congr_of_eqOn (w := ŵ) (w' := w'') _ fun x hx => ?_).1]
    · exact hpath.2
    have hx' : x.2 ∈ p.adj (code j u) := by
      rw [p.adj_code hR hvŵ]
      exact Finset.mem_image.2 ⟨x, List.mem_toFinset.2 hx, rfl⟩
    rw [heq _ (hadj _ hx') (p.length_lt_of_mem_adj hx').le, hτŵ (hadj _ hx')]
  · rw [p.head?_eq hR hvŵ, ← hτŵ hv, ← heq _ hv le_rfl, hb]

/-- **A fresh word outside `R_ϱ` has an assurance answering *no*** [EgidyGlasserPleyer2026,
Claim 72, Cases 2 and 4]: for a safe triple and `u ∉ dom w` with `u ∉ R_ϱ`, some `τ ∈ D^w_ϱ(u)`
is defined only at `u` and answers *no* there. Claim 34 gives a valid extension answering *no* at
`u`, Claim 51 an assurance of `u` for it, Claim 54 that it is an assurance for `w`, and Claim 45
that its domain is `{u}`. -/
theorem Safe.exists_mem_assurances_eq_false (ht : t.Safe) {u : List Bool}
    (hu : u ∉ t.oracle.dom) (hR : u ∉ requiredCodewords t.rho) :
    ∃ τ ∈ assurances t u, τ.dom = {u} ∧ τ u = some false := by
  obtain ⟨w', hv, hle, -, hw'u⟩ := ht.exists_eq_false hu hR
  have hu' : u ∈ w'.dom := by simp [hw'u]
  obtain ⟨τ, hτ⟩ := hv.assurances_nonempty hu'
  refine ⟨τ, ht.toValid.assurances_subset_of_extends (extends_of_le hle) hv u hτ, ?_, ?_⟩
  · have hτ' := hτ
    rw [assurances, ite_eq_left hu'] at hτ'
    obtain ⟨p, hdom, -⟩ := hτ'
    rw [hdom, p.reach_eq_singleton hR, Finset.coe_singleton]
  · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (mem_dom_of_mem_assurances hτ)
    have := extends_of_mem_assurances hτ hu' hb
    rw [hb, ← hw'u, ← this]

/-- A valid extension `(w', ϱ, Δ)` of a safe triple has a valid extension defined at any given
word, by safety. -/
theorem Safe.exists_extends_mem_dom (ht : t.Safe) {w' : PartialOracle}
    (hv : ({ t with oracle := w' }).Valid) (hle : t ≤ { t with oracle := w' }) (u : List Bool) :
    ∃ w'' : PartialOracle, ({ t with oracle := w'' }).Valid ∧ t ≤ { t with oracle := w'' } ∧
      w'.Extends w'' ∧ u ∈ w''.dom := by
  obtain ⟨k, hk⟩ := hv.dom_eq
  obtain ⟨w'', hv'', hle'', hdom''⟩ := (ht.of_le hv hle).exists_le_dom_eq hk
    (le_max_left k u.length)
  refine ⟨w'', hv'', le_trans hle hle'', extends_of_le hle'', ?_⟩
  rw [hdom'']
  exact (le_max_right k u.length).trans (le_stage _)

end Triple

/-! ### Claim 80 -/

namespace Triple

variable {t : Triple} {T : PartialOracle}

/-- A defined answer other than *yes* is *no*. -/
private theorem eq_some_false {w : PartialOracle} {v : List Bool} (hv : v ∈ w.dom)
    (h : w v ≠ some true) : w v = some false := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
  cases b
  · exact hb
  · exact absurd hb h

/-- The cases of the proof of Claim 80 [EgidyGlasserPleyer2026]: the extension `wt` given by safety,
with the words of length `d_k` answered *yes* chosen as those `T` answers *yes* and a word `u` of
`S_{d_k}` outside `dom T`, agrees with `T` below `s_{k+1}`. -/
private theorem eq_of_length_lt {w' wt : PartialOracle} {k : ℕ} {u : List Bool}
    (hT : ∀ v ∈ T.dom, v.length ∉ stages ∪ searchLengths → T v = some false)
    (hvh : ({ t with oracle := wt }).Valid) (hext : w'.Extends wt)
    (hdom' : w'.dom = {v | v.length ≤ stage k}) (hdom : wt.dom = {v | v.length ≤ stage (k + 1)})
    (hW : ∀ v : List Bool, v.length = stage k + 1 →
      (wt v = some true ↔ v ∈ insert u {v | v.length = stage k + 1 ∧ T v = some true}))
    (huT : u ∉ T.dom) (hagree : Set.EqOn T w' (T.dom ∩ w'.dom)) {v : List Bool}
    (hv : v ∈ T.dom) (hlt : v.length < stage (k + 1)) : T v = wt v := by
  have hvt : v ∈ wt.dom := by rw [hdom]; exact hlt.le
  rcases Nat.lt_or_ge (stage k) v.length with h₁ | h₁
  · rcases Nat.lt_or_ge (stage k + 1) v.length with h₂ | h₂
    · have hns := notMem_stages_union_searchLengths h₂ hlt
      rw [hT v hv hns, eq_some_false hvt fun h => hns (hvh.length_mem h)]
    · have hlen : v.length = stage k + 1 := by omega
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hv
      rw [hb]
      cases b
      · refine (eq_some_false hvt fun h => ?_).symm
        rcases ((hW v hlen).1 h) with rfl | ⟨-, h'⟩
        · exact huT hv
        · simp [hb] at h'
      · exact ((hW v hlen).2 (Or.inr ⟨hlen, hb⟩)).symm
  · have hvw' : v ∈ w'.dom := by rw [hdom']; exact h₁
    rw [hagree ⟨hv, hvw'⟩, extends_iff_eqOn.mp hext hvw']

/-- One step of the proof of Claim 80 [EgidyGlasserPleyer2026]: a valid extension `w'` of a safe
triple, defined on `Σ≤s_k` and agreeing with `T`, has a valid extension defined on `Σ≤s_{k+1}`
that still agrees with `T`. It is the extension `wt` given by safety, changed at the words of
length `s_{k+1}` in `dom T` to the answers of `T`; Claim 33 shows that it is valid. -/
private theorem Safe.exists_agree_succ (ht : t.Safe) {F : Finset (List Bool)} (hF : T.dom ⊆ ↑F)
    (hT : ∀ v ∈ T.dom, v.length ∉ stages ∪ searchLengths → T v = some false)
    (henc : ∀ v ∈ T.dom, v ∈ requiredCodewords t.rho → ∀ w'' : PartialOracle,
      (∀ x ∈ T.dom, x.length ≤ v.length → w'' x = T x) → EncodesAt w'' v)
    {m k : ℕ} (hm : t.oracle.dom = {v | v.length ≤ stage m}) (hmk : m ≤ k)
    (hcard : F.card < 2 ^ solutionLength (stage k + 1)) {w' : PartialOracle}
    (hv : ({ t with oracle := w' }).Valid) (hle : t ≤ { t with oracle := w' })
    (hdom' : w'.dom = {v | v.length ≤ stage k}) (hagree : Set.EqOn T w' (T.dom ∩ w'.dom)) :
    ∃ w'' : PartialOracle, ({ t with oracle := w'' }).Valid ∧ t ≤ { t with oracle := w'' } ∧
      w''.dom = {v | v.length ≤ stage (k + 1)} ∧ Set.EqOn T w'' (T.dom ∩ w''.dom) := by
  classical
  obtain ⟨u, huS, huF⟩ := exists_mem_searchSpace_notMem F hcard
  have huT : u ∉ T.dom := fun h => huF (hF h)
  obtain ⟨wt, hvt, hlet, hdomt, hWt⟩ := ht.extend w' k hv hle hdom'
    (insert u {v | v.length = stage k + 1 ∧ T v = some true})
    (by rintro v (rfl | ⟨h, -⟩) <;> [exact length_eq_of_mem_searchSpace huS; exact h])
    ⟨u, Set.mem_insert_self _ _, huS⟩
  have hbelow := fun v hv hlt => eq_of_length_lt hT hvt (extends_of_le hlet) hdom' hdomt hWt huT
    hagree (v := v) hv hlt
  let ŵ : PartialOracle := fun v => if v.length = stage (k + 1) ∧ v ∈ T.dom then T v else wt v
  have hŵ (v : List Bool) (hv : v ∈ T.dom) (hlen : v.length ≤ stage (k + 1)) : ŵ v = T v := by
    by_cases h : v.length = stage (k + 1)
    · exact ite_eq_left ⟨h, hv⟩
    · exact (ite_eq_right fun h' => h h'.1).trans (hbelow v hv (lt_of_le_of_ne hlen h)).symm
  have hdomŵ : ŵ.dom = wt.dom := by
    ext v
    change (if _ then T v else wt v).isSome ↔ (wt v).isSome
    by_cases h : v.length = stage (k + 1) ∧ v ∈ T.dom
    · rw [ite_eq_left h]
      exact iff_of_true h.2 (show v ∈ wt.dom by rw [hdomt]; exact h.1.le)
    · rw [ite_eq_right h]
  have hne : t.oracle ≠ wt := fun h => by
    have := (show List.replicate (stage (k + 1)) false ∈ wt.dom by rw [hdomt]; simp)
    rw [← h, hm] at this
    have := stage_strictMono.le_iff_le.1 (by simpa using this)
    omega
  obtain ⟨hvh, hleh, -⟩ := ht.toValid.valid_of_eqOn hvt (le_trans hle hlet) hne hdomt hdomŵ
    (fun v (hv : v.length < stage (k + 1)) => by simp [ŵ, hv.ne])
    (fun v hlen hne hR => by
      have hvT : v ∈ T.dom := by
        by_contra h
        exact hne (ite_eq_right fun h' => h h'.2)
      exact henc v hvT hR ŵ fun x hx hxv => hŵ x hx (hxv.trans hlen.le))
  refine ⟨ŵ, hvh, hleh, hdomŵ.trans hdomt, fun v ⟨hv, hvŵ⟩ => ?_⟩
  rw [hdomŵ, hdomt] at hvŵ
  exact (hŵ v hv hvŵ).symm

/-- **Claim 80, repeated** [EgidyGlasserPleyer2026, proofs of Claims 80 and 71]: let `(w, ϱ, Δ)`
be safe and let `T` be a partial oracle whose domain lies in a set `F` of fewer than `2 ^ l(‖w‖)`
words, that agrees with `w`, answers *no* on words whose length is neither a stage nor a search
length, and whose required codewords are answered truthfully by every oracle agreeing with `T` up to
their length. Then some valid extension `(w', ϱ, Δ)` extends `T`. -/
theorem Safe.exists_extends_of_agree (ht : t.Safe) {F : Finset (List Bool)} (hF : T.dom ⊆ ↑F)
    (hcard : F.card < 2 ^ solutionLength (domLength t.oracle).toNat)
    (hw : Set.EqOn T t.oracle (T.dom ∩ t.oracle.dom))
    (hT : ∀ v ∈ T.dom, v.length ∉ stages ∪ searchLengths → T v = some false)
    (henc : ∀ v ∈ T.dom, v ∈ requiredCodewords t.rho → ∀ w'' : PartialOracle,
      (∀ x ∈ T.dom, x.length ≤ v.length → w'' x = T x) → EncodesAt w'' v) :
    ∃ w' : PartialOracle, ({ t with oracle := w' }).Valid ∧ t ≤ { t with oracle := w' } ∧
      T.Extends w' := by
  obtain ⟨m, hm, hlen⟩ := ht.domLength_eq
  have hstep (k : ℕ) (hk : m ≤ k) : ∃ w' : PartialOracle, ({ t with oracle := w' }).Valid ∧
      t ≤ { t with oracle := w' } ∧ w'.dom = {v | v.length ≤ stage k} ∧
      Set.EqOn T w' (T.dom ∩ w'.dom) := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨t.oracle, ht.toValid, le_rfl, hm, hw⟩
    | succ k hk ih =>
      obtain ⟨w', hv, hle, hdom', hagree⟩ := ih
      refine ht.exists_agree_succ hF hT henc hm hk (hcard.trans_le ?_) hv hle hdom' hagree
      rw [hlen]
      exact Nat.pow_le_pow_right two_pos
        (solutionLength_mono (Nat.add_le_add_right (stage_strictMono.monotone hk) 1))
  -- A stage beyond every word of `F`.
  set K := max m (F.sup List.length)
  obtain ⟨w', hv, hle, hdom', hagree⟩ := hstep K (le_max_left _ _)
  refine ⟨w', hv, hle, extends_iff_eqOn.mpr fun v hv => (hagree ⟨hv, ?_⟩).symm⟩
  rw [hdom']
  calc v.length ≤ F.sup List.length := Finset.le_sup (f := List.length) (hF hv)
    _ ≤ K := le_max_right _ _
    _ ≤ stage K := le_stage K

/-- The domain of an assurance of `q` consists of words of length at most `|q|`. -/
theorem dom_subset_of_mem_assurances {q : List Bool} {τ : PartialOracle}
    (hτ : τ ∈ assurances t q) : τ.dom ⊆ {v | v.length ≤ q.length} := fun v hv => by
  by_cases hvq : v = q
  · exact (show v.length ≤ q.length from hvq ▸ le_rfl)
  · exact (length_lt_of_mem_assurances hτ hv hvq).le

open Classical in
/-- **Pairwise agreeing assurances are realized together** [EgidyGlasserPleyer2026, proofs of
Claims 80 and 71]: let `(w, ϱ, Δ)` be safe and let `τ_q ∈ D^w_ϱ(q)`, for `q` in a finite set `Q`,
pairwise agree, with fewer than `2 ^ l(‖w‖)` words in their domains in total. Then some valid
extension `(w', ϱ, Δ)` extends every `τ_q`. The source's union `T = ⋃ τ_q` is the partial oracle
answering as some `τ_q` defined at the word. -/
theorem Safe.exists_extends_of_pairwise (ht : t.Safe) {Q : Finset (List Bool)}
    {τ : List Bool → PartialOracle} (hτ : ∀ q ∈ Q, τ q ∈ assurances t q)
    (hpair : ∀ q ∈ Q, ∀ q' ∈ Q, Set.EqOn (τ q) (τ q') ((τ q).dom ∩ (τ q').dom))
    (hcard : ∑ q ∈ Q, (τ q).dom.ncard < 2 ^ solutionLength (domLength t.oracle).toNat) :
    ∃ w' : PartialOracle, ({ t with oracle := w' }).Valid ∧ t ≤ { t with oracle := w' } ∧
      ∀ q ∈ Q, (τ q).Extends w' := by
  let T : PartialOracle := fun v => if h : ∃ q ∈ Q, v ∈ (τ q).dom then τ h.choose v else none
  have hTq {q v : List Bool} (hq : q ∈ Q) (hv : v ∈ (τ q).dom) : T v = τ q v := by
    have h : ∃ q ∈ Q, v ∈ (τ q).dom := ⟨q, hq, hv⟩
    exact (dite_eq_left h).trans (hpair _ h.choose_spec.1 q hq ⟨h.choose_spec.2, hv⟩)
  have hTdom {v : List Bool} (hv : v ∈ T.dom) : ∃ q ∈ Q, v ∈ (τ q).dom := by
    by_contra h
    exact absurd (dite_eq_right h : T v = none) (Option.isSome_iff_ne_none.mp hv)
  set S : Set (List Bool) := ⋃ q ∈ Q, (τ q).dom
  have hS : S.Finite := Set.Finite.biUnion Q.finite_toSet fun q hq =>
    (List.finite_length_le Bool q.length).subset (dom_subset_of_mem_assurances (hτ q hq))
  obtain ⟨w', hv, hle, hext⟩ := ht.exists_extends_of_agree (T := T) (F := hS.toFinset)
    (fun v hv => by
      obtain ⟨q, hq, hvq⟩ := hTdom hv
      exact hS.mem_toFinset.2 (Set.mem_iUnion₂.2 ⟨q, hq, hvq⟩))
    (by rw [← Set.ncard_eq_toFinset_card S hS]
        exact (Finset.set_ncard_biUnion_le Q _).trans_lt hcard)
    (fun v ⟨hvT, hvw⟩ => by
      obtain ⟨q, hq, hvq⟩ := hTdom hvT
      rw [hTq hq hvq]
      exact eqOn_of_mem_assurances (hτ q hq) ⟨hvq, hvw⟩)
    (fun v hvT hlen => by
      obtain ⟨q, hq, hvq⟩ := hTdom hvT
      rw [hTq hq hvq]
      exact ht.eq_some_false_of_mem_assurances (hτ q hq) hvq hlen)
    (fun v hvT hR w'' heq => by
      obtain ⟨q, hq, hvq⟩ := hTdom hvT
      refine ht.encodesAt_of_eqOn_assurance (hτ q hq) hvq hR fun x hx hxv => ?_
      have hxT : x ∈ T.dom := by rw [mem_dom, hTq hq hx]; exact hx
      rw [heq x hxT hxv, hTq hq hx])
  refine ⟨w', hv, hle, fun q hq => (fun v b hvb => hext ?_)⟩
  rw [hTq hq (by simp [hvb]), hvb]

end Triple

end Cslib.Complexity.EgidyGlasserPleyer
