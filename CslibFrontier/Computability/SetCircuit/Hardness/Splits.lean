/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/
module

-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.SetCircuit.Hardness.Defs
import CslibFrontier.Computability.SetCircuit.Hardness.Constructible
import CslibFrontier.Computability.SetCircuit.Hardness.NumberTheory
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rules on all splits of shaped numbers

Proposition 5.2 of [Anonymous][Anonymous2026SetCircuits]: with one more complex addition, a
constructible family containing `Pow` and `PP` can add the set of shaped numbers all of whose
splits `(t, y)` satisfy a rule `φ` that looks at the address `(t - T) / 10` modulo `K` and at the
membership of `y` in finitely many members `Y i` of the family. We also prove the first part of
Proposition 5.6: a circuit for a constructible singleton family `{W}` turns into one whose output
is `{D (J N + 2 ^ λ - 1) | N ∈ W}`.

The proof of Proposition 5.2 writes the set as `(Z₁ + Z₂) \ ⋃ κ, (X κ + Bad κ)` with
`Z₁ = Pow ∩ (63 ℕ + 1) = {2 ^ z | 6 ∣ z}`, `Z₂ = {2 dpow u | u > T, u ≡ T (mod 30)}`,
`X κ = {dpow t | t > T, t ≡ T + 10 κ (mod 10 K)}` and `Bad κ = {y > 0 | ¬φ κ ([y ∈ Y i])ᵢ}` for
`κ = 0, 3, …, K - 3`. That `Z₂` and `X κ` are free uses the number-theoretic fact that a residue
class of double powers is `PP` intersected with an ultimately periodic set,
`exists_up_dpow_mod`.

The source fixes an even `T ≥ 200`; the proof of Proposition 5.2 needs no bound on `T` (the
congruences `u ≡ T (mod 30)` with `u > T` already force `u ≥ 30`), and that of the first part of
Proposition 5.6 needs neither a bound on `T` nor that `W` consists of shaped numbers.

## Main results

* `Cslib.SetCircuit.Hardness.Constructible.insert_rulesOnSplits`: Proposition 5.2.
* `Cslib.SetCircuit.Hardness.exists_circuit_eval_eq_image_J`: Proposition 5.6, first part.

## References

* [Anonymous, *Between Fortnow's undecidability theorem and the Goldbach circuit*
  (AI-generated, unrefereed)][Anonymous2026SetCircuits]
-/

public section

namespace Cslib.SetCircuit.Hardness

open scoped Pointwise
open Circuit

private theorem two_pow_mod_63 (z : ℕ) : 2 ^ z % 63 = 1 ↔ 6 ∣ z := by
  have h6 : 2 ^ z % 63 = 2 ^ (z % 6) % 63 := by
    conv_lhs => rw [← Nat.mod_add_div z 6, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 6)]
    norm_num
  rw [h6, Nat.dvd_iff_mod_eq_zero]
  have := Nat.mod_lt z (show 6 > 0 by norm_num)
  interval_cases z % 6 <;> simp

/-- The arithmetic of addresses: for `t > T`, the split condition `t ≡ T (mod 30)` together with
address `≡ 3 m (mod 3 K')` is the congruence `t ≡ T + 30 m (mod 30 K')`. -/
private theorem split_mod_iff {T t K' m : ℕ} (hTt : T < t) (hm : m < K') :
    (t % 30 = T % 30 ∧ (t - T) / 10 % (3 * K') = 3 * m) ↔
      t % (10 * (3 * K')) = (T + 30 * m) % (10 * (3 * K')) := by
  obtain ⟨d, rfl⟩ : ∃ d, t = T + d := ⟨t - T, by omega⟩
  rw [Nat.add_sub_cancel_left, show 10 * (3 * K') = 30 * K' by ring]
  have h1 : (T + d) % (30 * K') = (T + 30 * m) % (30 * K') ↔ d % (30 * K') = 30 * m := by
    have hlt : 30 * m % (30 * K') = 30 * m := Nat.mod_eq_of_lt (by omega)
    constructor
    · intro h
      have := Nat.ModEq.add_left_cancel' T h
      rwa [Nat.ModEq, hlt] at this
    · intro h
      exact Nat.ModEq.add_left T (show d % (30 * K') = 30 * m % (30 * K') by rw [hlt, h])
  rw [h1, show (T + d) % 30 = T % 30 ↔ d % 30 = 0 by omega]
  constructor
  · rintro ⟨hd, hv⟩
    obtain ⟨e, rfl⟩ : ∃ e, d = 30 * e := ⟨d / 30, by omega⟩
    rw [show 30 * e / 10 = 3 * e by omega, Nat.mul_mod_mul_left] at hv
    rw [Nat.mul_mod_mul_left]
    omega
  · intro hd
    have := Nat.mod_add_div d (30 * K')
    rw [hd] at this
    generalize d / (30 * K') = q at this
    obtain rfl : d = 30 * (m + K' * q) := by rw [← this]; ring
    refine ⟨by omega, ?_⟩
    rw [show 30 * (m + K' * q) / 10 = 3 * (m + K' * q) by omega,
      Nat.mul_mod_mul_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

private theorem exists_address_mod {T t K' : ℕ} (hK' : 0 < K') (h : t % 30 = T % 30)
    (hTt : T < t) : ∃ m < K', (t - T) / 10 % (3 * K') = 3 * m := by
  obtain ⟨e, he⟩ : ∃ e, t - T = 30 * e := ⟨(t - T) / 30, by omega⟩
  refine ⟨e % K', Nat.mod_lt _ hK', ?_⟩
  rw [he, show 30 * e / 10 = 3 * e by omega, Nat.mul_mod_mul_left]

/-- The shaped numbers are the sums of `2 ^ z` with `6 ∣ z` and `2 dpow u` with `u > T`,
`u ≡ T (mod 30)`. -/
private theorem shaped_eq_add {T : ℕ} {U : Set ℕ}
    (hU : dpow '' {j | 4 ≤ j ∧ j % 30 = T % 30} = PP ∩ U) :
    {N | IsShaped T N} =
      Pow ∩ {n | n % 63 = 1} + affine 2 0 (PP ∩ U ∩ {n | dpow T < n}) := by
  rw [← hU]
  ext N
  simp only [IsShaped, Set.mem_ofPred_eq, Set.mem_add, Set.mem_inter_iff, Pow, Set.mem_range,
    affine, Set.mem_image]
  constructor
  · rintro ⟨z, u, hz, hu, hu30, rfl⟩
    exact ⟨2 ^ z, ⟨⟨z, rfl⟩, (two_pow_mod_63 z).2 hz⟩, _,
      ⟨dpow u, ⟨⟨u, ⟨by omega, hu30⟩, rfl⟩, dpow_lt_dpow.2 hu⟩, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨⟨z, rfl⟩, hz⟩, _, ⟨_, ⟨⟨u, ⟨-, hu30⟩, rfl⟩, hu⟩, rfl⟩, rfl⟩
    exact ⟨z, u, (two_pow_mod_63 z).1 hz, dpow_lt_dpow.1 hu, hu30, by ring⟩

/-- The numbers with a split whose address is `3 m` modulo `3 K'` and whose summand violates the
rule. -/
private theorem iUnion_bad_eq {T K' s : ℕ} (hK' : 0 < K') {Y : Fin s → Set ℕ}
    (φ : ℕ → (Fin s → Prop) → Prop) {U : Fin K' → Set ℕ}
    (hU : ∀ m : Fin K', dpow '' {j | 4 ≤ j ∧ j % (10 * (3 * K')) =
      (T + 30 * m) % (10 * (3 * K'))} = PP ∩ U m) :
    (⋃ m ∈ (Finset.univ : Finset (Fin K')), (PP ∩ U m ∩ {n | dpow T < n}) +
        ({y | 0 < y} ∩ {y | ¬φ (3 * m) fun i => y ∈ Y i})) =
      {N | ∃ t y, IsSplit T N t y ∧ ¬φ ((t - T) / 10 % (3 * K')) fun i => y ∈ Y i} := by
  ext N
  simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_add, ← hU,
    Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred_eq, IsSplit]
  constructor
  · rintro ⟨m, _, ⟨⟨t, ⟨-, ht⟩, rfl⟩, hTt⟩, y, ⟨hy, hφ⟩, rfl⟩
    have hTt := dpow_lt_dpow.1 hTt
    obtain ⟨h30, hv⟩ := (split_mod_iff hTt m.isLt).2 ht
    exact ⟨t, y, ⟨rfl, hy, hTt, h30⟩, by rwa [hv]⟩
  · rintro ⟨t, y, ⟨rfl, hy, hTt, h30⟩, hφ⟩
    obtain ⟨m, hm, hv⟩ := exists_address_mod hK' h30 hTt
    refine ⟨⟨m, hm⟩, _, ⟨⟨t, ⟨by omega, (split_mod_iff hTt hm).1 ⟨h30, hv⟩⟩, rfl⟩,
      dpow_lt_dpow.2 hTt⟩, y, ⟨hy, by rwa [← hv]⟩, rfl⟩

/-- **Proposition 5.2** (rules on all splits). Let `F` be `(k, ℓ)`-constructible with
`Pow, PP ∈ F`, let `Y i ∈ F`, let `K` be a positive multiple of `3` and `φ` a rule. Then adding
the set of shaped numbers `N` all of whose splits `(t, y)` satisfy
`φ (((t - T) / 10) % K) ([y ∈ Y i])ᵢ` costs one complex addition.
The number theory used is `exists_up_dpow_mod`. -/
theorem Constructible.insert_rulesOnSplits {T k ℓ s K : ℕ} {F : Set (Set ℕ)}
    (h : Constructible k ℓ F) (hPow : Pow ∈ F) (hPP : PP ∈ F) {Y : Fin s → Set ℕ}
    (hY : ∀ i, Y i ∈ F) (hK : 0 < K) (hK3 : 3 ∣ K) (φ : ℕ → (Fin s → Prop) → Prop) :
    Constructible k (ℓ + 1) (insert {N | IsShaped T N ∧ ∀ t y, IsSplit T N t y →
      φ (((t - T) / 10) % K) (fun i => y ∈ Y i)} F) := by
  obtain ⟨K', rfl⟩ := hK3
  have hK' : 0 < K' := by omega
  obtain ⟨U₀, hU₀, hU₀eq⟩ := exists_up_dpow_mod (π := 30) (c := T) (by norm_num)
  choose U hU hUeq using fun m : Fin K' =>
    exists_up_dpow_mod (π := 10 * (3 * K')) (c := T + 30 * m) (by omega)
  set Z₁ := Pow ∩ {n | n % 63 = 1}
  set Z₂ := affine 2 0 (PP ∩ U₀ ∩ {n | dpow T < n})
  set X : Fin K' → Set ℕ := fun m => PP ∩ U m ∩ {n | dpow T < n}
  set Bad : Fin K' → Set ℕ := fun m => {y | 0 < y} ∩ {y | ¬φ (3 * m) fun i => y ∈ Y i}
  -- the free sets
  have h₁ : Constructible k ℓ (insert Z₂ (insert Z₁ F)) := by
    have g := (h.insert_of_ultimatelyPeriodic (X := {n | n % 63 = 1})
      (.of_forall (p := 63) (by norm_num) fun n => by simp only [Set.mem_ofPred_eq]; omega))
    have g := g.insert_inter (X := Pow) (Y := {n | n % 63 = 1}) (by simp [hPow]) (by simp)
    have g := ((g.insert_of_ultimatelyPeriodic hU₀).insert_inter (X := PP) (Y := U₀)
      (by simp [hPP]) (by simp)).insert_of_ultimatelyPeriodic (ultimatelyPeriodic_lt (dpow T))
    have g := (g.insert_inter (X := PP ∩ U₀) (Y := {n | dpow T < n}) (by simp)
      (by simp)).insert_affine (X := PP ∩ U₀ ∩ {n | dpow T < n}) (by simp) 2 0
    refine g.subset (Set.insert_subset (by simp [Z₂]) (Set.insert_subset (by simp [Z₁]) ?_))
    intro Y hY
    simp [hY]
  have h₂ := h₁.union_range (f := X) fun m G hG hG' => by
    have g := ((hG'.insert_of_ultimatelyPeriodic (hU m)).insert_inter (X := PP) (Y := U m)
      (by simp [hG (by simp [hPP] : PP ∈ insert Z₂ (insert Z₁ F))]) (by simp))
      |>.insert_of_ultimatelyPeriodic (ultimatelyPeriodic_lt (dpow T))
    have g := g.insert_inter (X := PP ∩ U m) (Y := {n | dpow T < n}) (by simp) (by simp)
    refine g.subset (Set.insert_subset (by simp [X]) ?_)
    intro Y hY
    simp [hY]
  have h₃ := h₂.union_range (f := Bad) fun m G hG hG' => by
    have g := (hG'.insert_setOf (Y := Y) (fun i => hG (by simp [hY i]))
      fun P => ¬φ (3 * m) P).insert_of_ultimatelyPeriodic (ultimatelyPeriodic_lt 0)
    have g := g.insert_inter (X := {y | 0 < y}) (Y := {y | ¬φ (3 * m) fun i => y ∈ Y i})
      (by simp) (by simp)
    refine g.subset (Set.insert_subset (by simp [Bad]) ?_)
    intro Y hY
    simp [hY]
  -- one complex addition
  set U' : Option (Fin K') → Set ℕ := fun o => o.elim Z₁ X
  set W' : Option (Fin K') → Set ℕ := fun o => o.elim Z₂ Bad
  have h₄ := h₃.union_range_add (U := U') (W := W')
    (fun o => by cases o <;> simp [U']) (fun o => by cases o <;> simp [W'])
  -- the Boolean combination
  have hmem : ∀ m ∈ (Finset.univ : Finset (Fin K')), X m + Bad m ∈
      insert Z₂ (insert Z₁ F) ∪ Set.range X ∪ Set.range Bad ∪
        Set.range fun o => U' o + W' o := fun m _ => Or.inr ⟨some m, rfl⟩
  have h₅ := (h₄.insert_biUnion Finset.univ hmem).insert_compl
    (X := ⋃ m ∈ (Finset.univ : Finset (Fin K')), X m + Bad m) (Set.mem_insert_self _ _)
  have h₆ := h₅.insert_inter (X := Z₁ + Z₂) (Y := (⋃ m ∈ (Finset.univ : Finset (Fin K')),
    X m + Bad m)ᶜ) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨none, rfl⟩)))
    (by simp)
  refine h₆.subset (Set.insert_subset ?_ ?_)
  · convert Set.mem_insert_self _ _ using 1
    rw [iUnion_bad_eq hK' φ hUeq,
      show Z₁ + Z₂ = {N | IsShaped T N} from (shaped_eq_add hU₀eq).symm]
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_exists, not_and,
      not_not]
  · intro Y hY
    simp [hY]

/-- **Proposition 5.6**, first part: from a circuit for the constructible family `{W}` we get a
well-formed circuit with the same budget whose output is `{D (J N + 2 ^ λ - 1) | N ∈ W}` for an
admissible `D` and an even `λ ≥ 4`, which can be chosen at least any given `λ₀`. -/
theorem exists_circuit_eval_eq_image_J {T k ℓ : ℕ} {W : Set ℕ} (h : Constructible k ℓ {W})
    (lam₀ : ℕ) :
    ∃ C : Circuit, C.WellFormed ∧ C.complexMulCount ≤ k ∧ C.complexAddCount ≤ ℓ ∧
      ∃ D, Admissible D ∧ ∃ lam, lam₀ ≤ lam ∧ 4 ≤ lam ∧ Even lam ∧
        C.eval = (fun N => D * (J T * N + 2 ^ lam - 1)) '' W := by
  obtain ⟨C, hC, hk, hl, hW⟩ := h
  obtain ⟨θ, D, hD, hv⟩ := hW W rfl
  set lam := 2 * (J T * θ + lam₀ + 2)
  obtain ⟨P, hP⟩ : ∃ P, 2 ^ lam = P + 1 := ⟨2 ^ lam - 1, by
    have : 0 < 2 ^ lam := by positivity
    omega⟩
  have hlt : lam < 2 ^ lam := Nat.lt_two_pow_self
  have hJθ : J T * θ ≤ D * P := by
    have : P ≤ D * P := Nat.le_mul_of_pos_left P hD.pos
    omega
  obtain ⟨C₁, h₁, hv₁⟩ := exists_extends_dilate hC hv (J T)
  obtain ⟨C₂, h₂, hv₂⟩ := exists_extends_translate h₁.wellFormed hv₁ (D * P - J T * θ)
  obtain ⟨C₃, h₃, heval⟩ := hv₂.exists_extends_eval h₂.wellFormed
  refine ⟨C₃, h₃.wellFormed, ?_, ?_, D, hD, lam, by omega, by omega, even_two_mul _, ?_⟩
  · have := h₁.2.2.1; have := h₂.2.2.1; have := h₃.2.2.1; omega
  · have := h₁.2.2.2; have := h₂.2.2.2; have := h₃.2.2.2; omega
  rw [heval, affine, Set.image_image, Set.image_image]
  congr 1
  funext N
  rw [hP, show J T * N + (P + 1) - 1 = J T * N + P by omega,
    show J T * (D * N + θ) = D * (J T * N) + J T * θ by ring, mul_add]
  omega

end Cslib.SetCircuit.Hardness
