/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.OmegaCodes
public import CslibFrontier.Computability.Languages.Code.RegularDecision
import CslibFrontier.Foundations.Data.List.Append

/-!
# Deciding bounded deciphering delay for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
classes `L_rdecodable` and `L_ldecodable` of right and left decodable codes as decidable for
regular languages, citing [20]. A code is right decodable (Definition 4.4, p. 538, for the
noiseless channel and η = *) if it has a finite deciphering delay (`HasDecipheringDelay`). This
module proves the `L_rdecodable` entry: for a finite DFA `M` over a finite alphabet, it is
decidable whether `M.accepts` is a code with a finite deciphering delay
(`decidableRightDecodableAccepts`).

A failure of delay `d` consists of codewords `u ≠ u'`, a product `v` of `d` codewords and a
message `w` with `u v` a prefix of `u' w`. Such a failure is guessed as a word `x = u v` with two
marking tracks, each marking the last letter of every factor: the first track is the
factorization `u, v₁, …, v_d`, checked by `pairDFA.cutDFA M`; the second one is a factorization of
a prefix of `x` over `M.accepts` followed by a proper prefix of a codeword, checked by
`liveCutDFA M`; and `firstMarkDFA` checks that the first marks of the two tracks, which end `u`
and `u'`, are at different positions. With `delayDFA M` the product of these automata,
`M.accepts` (without the empty word) fails delay `d` iff `delayDFA M` accepts a word whose first
track has `d + 1` marks (`not_hasDecipheringDelay_accepts_iff`).

A pumping argument on blocks ending with a mark of the first track shows that if `delayDFA M`
accepts a word with more marks than it has states, then some reachable and co-accessible state
lies on a cycle reading a mark of the first track; conversely such a cycle gives accepted words
with arbitrarily many marks. Since a delay `d` is also a delay for every `d' ≥ d`
(`HasDecipheringDelay.mono`), `M.accepts` has some deciphering delay iff no such cycle exists
(`exists_hasDecipheringDelay_accepts_iff`), which is checked by reachability in `delayDFA M` and
in its product with a two-state automaton recording whether a mark has been read.

The source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results
here hold for every finite alphabet. The table cites [20] and gives no procedure; the procedure
here is original. The `L_ldecodable` entry (deciphering delay of the reversal) is decided in
`CslibFrontier.Computability.Languages.Code.RegularLeftDecodable` by running this procedure on an
automaton for the reversed language.

## Main definitions

* `Cslib.Language.firstMarkDFA`, `Cslib.Language.liveCutDFA`, `Cslib.Language.delayDFA`: the
  automata above.
* `Cslib.Language.firstMark`: the first-track mark of a letter, counted in the main results.

## Main results

* `Cslib.Language.not_hasDecipheringDelay_accepts_iff`: the automaton characterization of a fixed
  delay.
* `Cslib.Language.exists_hasDecipheringDelay_accepts_iff`: the cycle criterion for a finite
  delay.
* `Cslib.Language.decidableRightDecodableAccepts`: the decision procedure for `L_rdecodable`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory
open Cslib.ForMathlib.List (exists_cut_of_prefix)

universe u v

variable {α : Type u} {σ : Type v}

/-! ### Pumping marks -/

section Pumping

variable {β : Type*} {Q : Type*}

/-- A word splits into blocks with exactly one marked letter each, followed by unmarked
letters. -/
private theorem exists_blocks (f : β → Bool) (z : List β) : ∃ B : List (List β), ∃ tl : List β,
    z = B.flatten ++ tl ∧ (∀ b ∈ B, b.countP f = 1) ∧ tl.countP f = 0 := by
  induction z with
  | nil => exact ⟨[], [], rfl, by simp, rfl⟩
  | cons x z ih =>
    obtain ⟨B, tl, rfl, hB, htl⟩ := ih
    by_cases hx : f x = true
    · refine ⟨[x] :: B, tl, rfl, ?_, htl⟩
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨by simp [hx], hB⟩
    · cases B with
      | nil => exact ⟨[], x :: tl, rfl, by simp, by simp [hx, htl]⟩
      | cons b B =>
        refine ⟨(x :: b) :: B, tl, rfl, ?_, htl⟩
        simp only [List.mem_cons, forall_eq_or_imp] at hB ⊢
        exact ⟨by simp [hx, hB.1], hB.2⟩

private theorem countP_flatten_of_forall (f : β → Bool) {B : List (List β)}
    (hB : ∀ b ∈ B, b.countP f = 1) : B.flatten.countP f = B.length := by
  simp [List.countP_flatten, List.map_congr_left hB]

/-- The automaton reading whole blocks, accepting when the remaining tail `tl` leads `P` to
acceptance. -/
private def blockDFA (P : DFA β Q) (tl : List β) : DFA (List β) Q where
  step s b := P.evalFrom s b
  start := P.start
  accept := {s | P.evalFrom s tl ∈ P.accept}

private theorem blockDFA_evalFrom (P : DFA β Q) (tl : List β) (s : Q) (B : List (List β)) :
    (blockDFA P tl).evalFrom s B = P.evalFrom s B.flatten := by
  induction B generalizing s with
  | nil => rfl
  | cons b B ih =>
    rw [DFA.evalFrom_cons, List.flatten_cons, DFA.evalFrom_of_append]
    exact ih _

/-- If a DFA accepts a word with at least as many marked letters as it has states, then some
reachable state from which an accepting state is reachable lies on a cycle reading a marked
letter. -/
private theorem exists_cycle_of_card_le [Fintype Q] (P : DFA β Q) (f : β → Bool)
    {z : List β} (hz : z ∈ P.accepts) (hN : Fintype.card Q ≤ z.countP f) :
    ∃ q, (∃ x, P.evalFrom P.start x = q) ∧ (∃ t, P.evalFrom q t ∈ P.accept) ∧
      ∃ y, 0 < y.countP f ∧ P.evalFrom q y = q := by
  obtain ⟨B, tl, rfl, hB, htl⟩ := exists_blocks f z
  rw [List.countP_append, countP_flatten_of_forall f hB, htl, Nat.add_zero] at hN
  obtain ⟨q, a, b, c, rfl, -, hb, ha, hbq, hc⟩ :=
    (blockDFA P tl).evalFrom_split (s := P.start) hN rfl
  refine ⟨q, ⟨a.flatten, by rw [← blockDFA_evalFrom P tl, ha]⟩, ⟨c.flatten ++ tl, ?_⟩,
    ⟨b.flatten, ?_, by rw [← blockDFA_evalFrom P tl, hbq]⟩⟩
  · have hz' : P.evalFrom P.start ((a ++ b ++ c).flatten ++ tl) ∈ P.accept := hz
    rw [DFA.evalFrom_of_append, ← blockDFA_evalFrom P tl, ← hc] at hz'
    rwa [DFA.evalFrom_of_append, ← blockDFA_evalFrom P tl]
  · rw [countP_flatten_of_forall f fun y hy => hB y (by simp [hy])]
    exact List.length_pos_of_ne_nil hb

/-- A reachable state from which an accepting state is reachable and which lies on a cycle
reading a marked letter yields accepted words with arbitrarily many marked letters. -/
private theorem exists_le_countP_of_cycle (P : DFA β Q) (f : β → Bool) {q : Q}
    (hx : ∃ x, P.evalFrom P.start x = q) (ht : ∃ t, P.evalFrom q t ∈ P.accept)
    (hy : ∃ y, 0 < y.countP f ∧ P.evalFrom q y = q) (k : ℕ) :
    ∃ z ∈ P.accepts, k ≤ z.countP f := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨t, ht⟩ := ht
  obtain ⟨y, hy, hyq⟩ := hy
  have hpow : P.evalFrom (P.evalFrom P.start x) (List.replicate k y).flatten =
      P.evalFrom P.start x :=
    DFA.evalFrom_of_pow _ hyq (Language.mem_kstar.mpr
      ⟨List.replicate k y, rfl, fun w hw => List.eq_of_mem_replicate hw⟩)
  refine ⟨x ++ (List.replicate k y).flatten ++ t, ?_, ?_⟩
  · change P.evalFrom P.start _ ∈ P.accept
    rwa [DFA.evalFrom_of_append, DFA.evalFrom_of_append, hpow]
  · rw [List.countP_append, List.countP_append, List.countP_flatten, List.map_replicate,
      List.sum_replicate, smul_eq_mul]
    have : k ≤ k * y.countP f := Nat.le_mul_of_pos_right k hy
    omega

end Pumping

/-! ### The automata -/

/-- Compare the positions of the first marks of two marking tracks: the state `none` means that
neither track has been marked yet, `some true` that the first marks are at different positions,
and `some false` that they are at the same position. -/
@[expose] def firstMarkDFA : DFA (Bool × Bool) (Option Bool) where
  step := fun s (left, right) => s.elim (if left || right then some (left != right) else none) some
  start := none
  accept := {some true}

private theorem firstMarkDFA_evalFrom_some (b : Bool) (z : List (Bool × Bool)) :
    firstMarkDFA.evalFrom (some b) z = some b := by
  induction z with
  | nil => rfl
  | cons x z ih => exact ih

private theorem map_succ_inj {A B : Option ℕ} :
    A.map (· + 1) = B.map (· + 1) ↔ A = B :=
  (Option.map_injective fun _ _ h => Nat.succ.inj h).eq_iff

/-- `firstMarkDFA` accepts exactly the pairs of tracks whose first marks are at different
positions. -/
private theorem mem_accepts_firstMarkDFA {z : List (Bool × Bool)} :
    z ∈ firstMarkDFA.accepts ↔ z.findIdx? (·.1) ≠ z.findIdx? (·.2) := by
  change firstMarkDFA.evalFrom none z ∈ ({some true} : Set _) ↔ _
  induction z with
  | nil => simp
  | cons x z ih =>
    obtain ⟨l, r⟩ := x
    rw [DFA.evalFrom_cons]
    cases l <;> cases r
    · change firstMarkDFA.evalFrom none z ∈ _ ↔ _
      rw [ih]
      simp only [List.findIdx?_cons, Bool.false_eq_true, ↓reduceIte, ne_eq, map_succ_inj]
    · change firstMarkDFA.evalFrom (some true) z ∈ _ ↔ _
      rw [firstMarkDFA_evalFrom_some]
      simp [List.findIdx?_cons]
    · change firstMarkDFA.evalFrom (some true) z ∈ _ ↔ _
      rw [firstMarkDFA_evalFrom_some]
      simp [List.findIdx?_cons, eq_comm]
    · change firstMarkDFA.evalFrom (some false) z ∈ _ ↔ _
      rw [firstMarkDFA_evalFrom_some]
      simp [List.findIdx?_cons]

variable (M : DFA α σ) [DecidablePred (· ∈ M.accept)]

/-- `pairDFA.cutDFA M`, accepting also inside a factor that some nonempty word completes to a
word of `M.accepts`: it accepts the cut-marked factorizations over `M.accepts` followed by an
unmarked proper prefix of a word of `M.accepts`. -/
@[expose] def liveCutDFA : DFA (α × Bool) (Option (Option σ)) where
  step := (pairDFA.cutDFA M).step
  start := some none
  accept := {o | o = some none ∨ ∃ q, o = some (some q) ∧ ∃ t, t ≠ [] ∧ M.evalFrom q t ∈ M.accept}

omit [DecidablePred (· ∈ M.accept)] in
private theorem exists_ne_nil_iff (q : σ) :
    (∃ t, t ≠ [] ∧ M.evalFrom q t ∈ M.accept) ↔
      ∃ a : α, ∃ t, t ∈ ({ M with start := M.step q a } : DFA α σ).accepts :=
  ⟨fun ⟨t, ht, h⟩ => by
    obtain ⟨a, t, rfl⟩ := List.exists_cons_of_ne_nil ht
    exact ⟨a, t, h⟩, fun ⟨a, t, h⟩ => ⟨a :: t, List.cons_ne_nil _ _, h⟩⟩

/-- Acceptance in `liveCutDFA M` is decidable for a finite automaton over a finite alphabet. -/
instance instDecidableMemAcceptLiveCutDFA [Fintype α] [Fintype σ] [DecidableEq σ] :
    DecidablePred (· ∈ (liveCutDFA M).accept)
  | none => isFalse (by simp [liveCutDFA])
  | some none => isTrue (Or.inl rfl)
  | some (some q) => decidable_of_iff (∃ a : α, ∃ t,
      t ∈ ({ M with start := M.step q a } : DFA α σ).accepts) (by
        rw [← exists_ne_nil_iff]
        simp [liveCutDFA])

private theorem mem_accepts_liveCutDFA {z : List (α × Bool)} :
    z ∈ (liveCutDFA M).accepts ↔ ∃ W, ∃ p : List α, (∀ v ∈ W, v ∈ M.accepts ∧ v ≠ []) ∧
      (p = [] ∨ ∃ t, t ≠ [] ∧ p ++ t ∈ M.accepts) ∧ z = encodeCuts W ++ p.map (·, false) := by
  change (pairDFA.cutDFA M).evalFrom (some none) z ∈ (liveCutDFA M).accept ↔ _
  have tail : ∀ {W : List (List α)}, (∀ v ∈ W, v ∈ M.accepts ∧ v ≠ []) → ∀ p : List α,
      ((pairDFA.cutDFA M).evalFrom (some none) (encodeCuts W ++ p.map (·, false)) ∈
        (liveCutDFA M).accept ↔ p = [] ∨ ∃ t, t ≠ [] ∧ p ++ t ∈ M.accepts) := by
    intro W hW p
    rw [DFA.evalFrom_of_append, cutDFA_evalFrom_encodeCuts M hW]
    by_cases hp : p = []
    · subst hp
      simp [liveCutDFA]
    · rw [cutDFA_evalFrom_map_false M none hp]
      simp only [liveCutDFA, Set.mem_ofPred_eq, Option.some.injEq, reduceCtorEq, false_or,
        exists_eq_left', hp, Option.getD_none]
      exact exists_congr fun t => and_congr_right fun _ => by
        change _ ↔ M.evalFrom M.start (p ++ t) ∈ M.accept
        rw [DFA.evalFrom_of_append]
  constructor
  · intro h
    have hne : (pairDFA.cutDFA M).evalFrom (some none) z ≠ none := by
      intro h0
      rw [h0] at h
      simp [liveCutDFA] at h
    rcases exists_of_cutDFA_evalFrom_ne_none M hne with ⟨w, rfl⟩ | ⟨s, Y, w, hs, hacc, hY, rfl⟩
    · refine ⟨[], w, by simp, ?_, by simp⟩
      exact (tail (W := []) (by simp) w).mp (by simpa using h)
    · have hW : ∀ v ∈ s :: Y, v ∈ M.accepts ∧ v ≠ [] := by
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨⟨hacc, hs⟩, hY⟩
      refine ⟨s :: Y, w, hW, (tail hW w).mp ?_, by rw [encodeCuts_cons]⟩
      rwa [encodeCuts_cons]
  · rintro ⟨W, p, hW, hp, rfl⟩
    exact (tail hW p).mpr hp

/-- The first mark of a letter of a two-track word. -/
@[expose] def firstMark : α × Bool × Bool → Bool := fun (_, l, _) => l

/-- The automaton of failures of a deciphering delay: the first marking track is a factorization
over `M.accepts`, the second one is accepted by `liveCutDFA M`, and their first marks differ. -/
@[expose] def delayDFA :
    DFA (α × Bool × Bool) (Option (Option σ) × Option (Option σ) × ULift.{v} (Option Bool)) :=
  ((pairDFA.cutDFA M).comap fun ((a, l, _) : α × Bool × Bool) => (a, l)).inter
    (((liveCutDFA M).comap fun ((a, _, r) : α × Bool × Bool) => (a, r)).inter
      ((DFA.reindex Equiv.ulift.symm firstMarkDFA).comap
        fun ((_, l, r) : α × Bool × Bool) => (l, r)))

/-- Acceptance in `delayDFA M` is decidable for a finite automaton over a finite alphabet. -/
instance instDecidableMemAcceptDelayDFA [Fintype α] [Fintype σ] [DecidableEq σ] :
    DecidablePred (· ∈ (delayDFA M).accept) := fun (s, t, c) =>
  inferInstanceAs (Decidable (s = some none ∧ t ∈ (liveCutDFA M).accept ∧ c.down = some true))

private theorem mem_accepts_delayDFA {z : List (α × Bool × Bool)} :
    z ∈ (delayDFA M).accepts ↔ z.map (fun x => (x.1, x.2.1)) ∈ (pairDFA.cutDFA M).accepts ∧
      z.map (fun x => (x.1, x.2.2)) ∈ (liveCutDFA M).accepts ∧
      z.map (fun x => (x.2.1, x.2.2)) ∈ firstMarkDFA.accepts := by
  rw [delayDFA, DFA.accepts_inter, Language.mem_inf, DFA.accepts_inter, Language.mem_inf,
    DFA.accepts_comap, DFA.accepts_comap, DFA.accepts_comap, DFA.accepts_reindex]
  rfl

omit [DecidablePred (· ∈ M.accept)] in
private theorem map_fst_live (W : List (List α)) (p : List α) :
    (encodeCuts W ++ p.map (·, false)).map Prod.fst = W.flatten ++ p := by
  simp [map_fst_encodeCuts, Function.comp_def]

omit [DecidablePred (· ∈ M.accept)] in
/-- A prefix `x` of a message `u' w` is a factorization `W` over `K`, starting with `u'` if it is
nonempty, followed by a proper prefix `p` of a codeword. -/
private theorem exists_decomposition_of_prefix {K : Set (List α)} (hnil : ∀ x ∈ K, x ≠ [])
    {u' x : List α} {w : List (List α)} (hu' : u' ∈ K) (hwK : ∀ z ∈ w, z ∈ K)
    (hp : x <+: u' ++ w.flatten) : ∃ W, ∃ p : List α,
      (∀ y ∈ W, y ∈ K ∧ y ≠ []) ∧ (p = [] ∨ ∃ t, t ≠ [] ∧ p ++ t ∈ K) ∧
      x = W.flatten ++ p ∧ (W = [] ∨ ∃ W', W = u' :: W') := by
  have hMs : ∀ y ∈ u' :: w, y ∈ K := List.forall_mem_cons.2 ⟨hu', hwK⟩
  have hW : ∀ j, ∀ y ∈ (u' :: w).take j, y ∈ K ∧ y ≠ [] := fun j y hy =>
    ⟨hMs y (List.mem_of_mem_take hy), hnil y (hMs y (List.mem_of_mem_take hy))⟩
  have hhead : ∀ j, (u' :: w).take j = [] ∨ ∃ W', (u' :: w).take j = u' :: W' := by
    rintro (_ | j) <;> simp
  obtain ⟨j, hj | ⟨c, t, hc, ht0, htc, hj⟩⟩ :=
    exists_cut_of_prefix (Ms := u' :: w) (by simpa only [List.flatten_cons] using hp)
  · exact ⟨_, [], hW j, Or.inl rfl, by rw [hj, List.append_nil], hhead j⟩
  · refine ⟨_, c.take t, hW j, Or.inr ⟨c.drop t, ?_, ?_⟩, hj, hhead j⟩
    · simp only [ne_eq, List.drop_eq_nil_iff, not_le]
      exact htc
    · rw [List.take_append_drop]
      exact hMs c (List.mem_of_getElem? hc)

omit [DecidablePred (· ∈ M.accept)] in
/-- A codeword `u` followed by `v` that is a factorization `W` over `K` followed by a proper prefix
`p` of a codeword, where `W` does not start with `u`, witnesses that delay `|v|` fails. -/
private theorem not_hasDecipheringDelay_of_decomposition {K : Set (List α)} {u p : List α}
    {v W : List (List α)} (hu : u ∈ K ∧ u ≠ []) (hvK : ∀ y ∈ v, y ∈ K) (hW : ∀ y ∈ W, y ∈ K)
    (hlive : p = [] ∨ ∃ t, t ≠ [] ∧ p ++ t ∈ K) (hx : u ++ v.flatten = W.flatten ++ p)
    (hne : ∀ u' W', W = u' :: W' → u ≠ u') : ¬HasDecipheringDelay K v.length := by
  intro hdelay
  rcases W with _ | ⟨u', W'⟩
  · rcases hlive with rfl | ⟨t, ht, hpt⟩
    · simp only [List.flatten_nil, List.append_nil, List.append_eq_nil_iff] at hx
      exact hu.2 hx.1
    · have heq := hdelay u hu.1 (p ++ t) hpt v [] rfl hvK (by simp) (by rw [hx]; simp)
      have := congrArg List.length heq
      have := List.length_pos_of_ne_nil ht
      have := congrArg List.length hx
      simp only [List.flatten_nil, List.nil_append, List.length_append] at *
      omega
  · have hW' : ∀ y ∈ W', y ∈ K := fun y hy => hW y (by simp [hy])
    have hu' : u' ∈ K := hW u' (by simp)
    rcases hlive with rfl | ⟨t, ht, hpt⟩
    · refine hne u' W' rfl (hdelay u hu.1 u' hu' v W' rfl hvK hW' ?_)
      rw [hx]
      simp
    · refine hne u' W' rfl (hdelay u hu.1 u' hu' v (W' ++ [p ++ t]) rfl hvK ?_ ?_)
      · simp only [List.mem_append, List.mem_singleton]
        rintro y (hy | rfl)
        · exact hW' y hy
        · exact hpt
      · rw [hx]
        simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.append_nil,
          List.append_assoc]
        exact List.prefix_append_right_inj _ |>.mpr
          (List.prefix_append_right_inj _ |>.mpr (List.prefix_append p t))

private theorem findIdx?_tracks {e₁ e₂ : List (α × Bool)} {z : List (α × Bool × Bool)}
    (h₁ : z.map (fun x => (x.1, x.2.1)) = e₁) (h₂ : z.map (fun x => (x.1, x.2.2)) = e₂) :
    (z.map fun x => (x.2.1, x.2.2)) ∈ firstMarkDFA.accepts ↔
      e₁.findIdx? (·.2) ≠ e₂.findIdx? (·.2) := by
  rw [mem_accepts_firstMarkDFA, List.findIdx?_map, List.findIdx?_map, ← h₁, ← h₂,
    List.findIdx?_map, List.findIdx?_map]
  rfl

/-- A failure of delay `d` gives a word accepted by `delayDFA M` with `d + 1` marks on the first
track. -/
private theorem exists_of_not_hasDecipheringDelay (hnil : ∀ x ∈ M.accepts, x ≠ []) {d : ℕ}
    (h : ¬HasDecipheringDelay (M.accepts : Set (List α)) d) :
    ∃ z ∈ (delayDFA M).accepts, z.countP firstMark = d + 1 := by
  simp only [HasDecipheringDelay, not_forall] at h
  obtain ⟨u, hu, u', hu', v, w, hv, hvK, hwK, hp, hne⟩ := h
  have hL : ∀ y ∈ u :: v, y ∈ M.accepts ∧ y ≠ [] :=
    List.forall_mem_cons.2 ⟨⟨hu, hnil u hu⟩, fun y hy => ⟨hvK y hy, hnil y (hvK y hy)⟩⟩
  obtain ⟨W, p, hW, hlive, hx, hWu⟩ := exists_decomposition_of_prefix hnil hu' hwK hp
  have hfst : (encodeCuts (u :: v)).map Prod.fst =
      (encodeCuts W ++ p.map (·, false)).map Prod.fst := by
    rw [map_fst_encodeCuts, map_fst_live, List.flatten_cons, hx]
  obtain ⟨hz₁, hz₂⟩ := map_zipWith_tracks hfst
  refine ⟨List.zipWith (fun x y => (x.1, x.2, y.2)) (encodeCuts (u :: v))
    (encodeCuts W ++ p.map (·, false)), (mem_accepts_delayDFA M).mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hz₁, mem_accepts_cutDFA]
    exact ⟨u :: v, hL, rfl⟩
  · rw [hz₂, mem_accepts_liveCutDFA]
    exact ⟨W, p, hW, hlive, rfl⟩
  · rw [findIdx?_tracks hz₁ hz₂, encodeCuts_cons, findIdx?_snd_markLast_append (hnil u hu)]
    rcases hWu with rfl | ⟨W', rfl⟩
    · rw [encodeCuts_nil, List.nil_append, List.findIdx?_eq_none_iff.mpr (by simp)]
      simp
    · rw [encodeCuts_cons, List.append_assoc, findIdx?_snd_markLast_append (hnil u' hu')]
      intro heq
      have hlen : u.length = u'.length := by
        have := List.length_pos_of_ne_nil (hnil u hu)
        have := List.length_pos_of_ne_nil (hnil u' hu')
        simp only [Option.some.injEq] at heq
        omega
      exact hne (List.IsPrefix.eq_of_length (List.prefix_of_prefix_length_le
        ((List.prefix_append u v.flatten).trans hp) (List.prefix_append u' _) hlen.le) hlen)
  · have h₁ := congrArg (List.countP (·.2)) hz₁
    rw [List.countP_map, countP_snd_encodeCuts fun y hy => (hL y hy).2] at h₁
    rw [← hv]
    exact h₁

/-- **Failures of a fixed deciphering delay, recognized by automata.** For `M.accepts` without
the empty word, delay `d` fails exactly when `delayDFA M` accepts a word whose first track has
`d + 1` marks. -/
theorem not_hasDecipheringDelay_accepts_iff (hst : M.start ∉ M.accept) (d : ℕ) :
    ¬HasDecipheringDelay (M.accepts : Set (List α)) d ↔
      ∃ z ∈ (delayDFA M).accepts, z.countP firstMark = d + 1 := by
  have hnil : ∀ x ∈ M.accepts, x ≠ [] := fun x hx h0 => hst (by subst h0; exact hx)
  constructor
  · exact exists_of_not_hasDecipheringDelay M hnil
  · rintro ⟨z, hz, hcount⟩
    obtain ⟨h₁, h₂, h₃⟩ := (mem_accepts_delayDFA M).mp hz
    obtain ⟨L, hL, he₁⟩ := (mem_accepts_cutDFA M).mp h₁
    obtain ⟨W, p, hW, hlive, he₂⟩ := (mem_accepts_liveCutDFA M).mp h₂
    have hlenL : L.length = d + 1 := by
      rw [← countP_snd_encodeCuts fun y hy => (hL y hy).2, he₁, List.countP_map]
      exact hcount
    obtain ⟨u, v, rfl⟩ : ∃ u v, L = u :: v := List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by omega))
    have hv : v.length = d := by simpa using hlenL
    have hu := hL u (by simp)
    have hx : u ++ v.flatten = W.flatten ++ p := by
      rw [← List.flatten_cons, ← map_fst_encodeCuts, ← map_fst_live, he₁, ← he₂,
        List.map_map, List.map_map]
      rfl
    have hfirst := (findIdx?_tracks he₁.symm he₂).mp h₃
    rw [← hv]
    refine not_hasDecipheringDelay_of_decomposition hu (fun y hy => (hL y (by simp [hy])).1)
      (fun y hy => (hW y hy).1) hlive hx ?_
    rintro u' W' rfl rfl
    apply hfirst
    rw [encodeCuts_cons, findIdx?_snd_markLast_append hu.2, encodeCuts_cons, List.append_assoc,
      findIdx?_snd_markLast_append hu.2]

/-- **Bound on the deciphering delay.** `M.accepts` (without the empty word) has a finite
deciphering delay iff no state of `delayDFA M` that is reachable and from which an accepting state
is reachable lies on a cycle reading a mark of the first track. -/
theorem exists_hasDecipheringDelay_accepts_iff [Finite σ] (hst : M.start ∉ M.accept) :
    (∃ d, HasDecipheringDelay (M.accepts : Set (List α)) d) ↔
      ∀ q, (∃ x, (delayDFA M).evalFrom (delayDFA M).start x = q) →
        (∃ t, (delayDFA M).evalFrom q t ∈ (delayDFA M).accept) →
          ¬∃ y, 0 < y.countP firstMark ∧ (delayDFA M).evalFrom q y = q := by
  constructor
  · rintro ⟨d₀, hd₀⟩ q hx ht hy
    obtain ⟨z, hz, hk⟩ := exists_le_countP_of_cycle (delayDFA M) firstMark hx ht hy
      (d₀ + 1)
    exact (not_hasDecipheringDelay_accepts_iff M hst (z.countP firstMark - 1)).mpr
      ⟨z, hz, by omega⟩ (hd₀.mono (by omega))
  · intro h
    have := Fintype.ofFinite σ
    refine ⟨Fintype.card (Option (Option σ) × Option (Option σ) × ULift.{v} (Option Bool)), ?_⟩
    by_contra hn
    obtain ⟨z, hz, hc⟩ := (not_hasDecipheringDelay_accepts_iff M hst _).mp hn
    obtain ⟨q, hx, ht, hy⟩ := exists_cycle_of_card_le (delayDFA M) firstMark hz (by omega)
    exact h q hx ht hy

/-- The automaton recording whether a mark of the first track has been read. -/
private def markSeenDFA : DFA (α × Bool × Bool) (ULift.{v} Bool) where
  step := fun b x => ⟨b.down || firstMark x⟩
  start := ⟨false⟩
  accept := {⟨true⟩}

private theorem markSeenDFA_evalFrom (b : Bool) (y : List (α × Bool × Bool)) :
    (markSeenDFA.{u, v} (α := α)).evalFrom ⟨b⟩ y = ⟨b || 0 < y.countP firstMark⟩ := by
  induction y generalizing b with
  | nil => simp
  | cons x y ih =>
    rw [DFA.evalFrom_cons]
    change markSeenDFA.evalFrom ⟨b || firstMark x⟩ y = _
    rw [ih, List.countP_cons]
    cases firstMark x <;> simp

private theorem exists_marked_cycle_iff (q) :
    (∃ y, 0 < y.countP firstMark ∧ (delayDFA M).evalFrom q y = q) ↔
      Cslib.ForMathlib.DFA.ReachesFrom ((delayDFA M).inter markSeenDFA) (q, ⟨false⟩)
        (· = (q, ⟨true⟩)) := by
  simp only [Cslib.ForMathlib.DFA.ReachesFrom, Cslib.ForMathlib.DFA.evalFrom_inter,
    markSeenDFA_evalFrom, Bool.false_or, Prod.mk.injEq, ULift.up.injEq, decide_eq_true_eq]
  exact exists_congr fun y => and_comm

/-- **Jürgensen–Konstantinidis, Table 9.1, row `L_rdecodable`.** Whether the language of a
finite DFA over a finite alphabet is a code with a finite deciphering delay (a right decodable
code, Definition 4.4 for the noiseless channel and η = *) is decidable. The procedure is original;
the table cites [20] and gives no procedure. -/
def decidableRightDecodableAccepts [Fintype α] [Fintype σ] [DecidableEq σ] :
    Decidable (IsUniquelyDecodable (M.accepts : Set (List α)) ∧
      ∃ d, HasDecipheringDelay (M.accepts : Set (List α)) d) :=
  haveI h₁ : ∀ q, Decidable (Cslib.ForMathlib.DFA.ReachesFrom (delayDFA M) q
      (· ∈ (delayDFA M).accept)) := fun q =>
    Cslib.ForMathlib.DFA.instDecidableReachesFrom (delayDFA M) q _
  haveI h₂ : ∀ q, Decidable (Cslib.ForMathlib.DFA.ReachesFrom ((delayDFA M).inter markSeenDFA)
      (q, ⟨false⟩) (· = (q, ⟨true⟩))) := fun q =>
    Cslib.ForMathlib.DFA.instDecidableReachesFrom _ _ _
  if hK : IsUniquelyDecodable (M.accepts : Set (List α)) then
    decidable_of_iff (∀ q ∈ (delayDFA M).reachFinset,
        Cslib.ForMathlib.DFA.ReachesFrom (delayDFA M) q (· ∈ (delayDFA M).accept) →
          ¬Cslib.ForMathlib.DFA.ReachesFrom ((delayDFA M).inter markSeenDFA) (q, ⟨false⟩)
            (· = (q, ⟨true⟩))) (by
      rw [and_iff_right hK, exists_hasDecipheringDelay_accepts_iff M hK.epsilon_notMem]
      refine forall_congr' fun q => ?_
      rw [DFA.mem_reachFinset_iff, exists_marked_cycle_iff]
      rfl)
  else isFalse fun h => hK h.1

end Cslib.Language
