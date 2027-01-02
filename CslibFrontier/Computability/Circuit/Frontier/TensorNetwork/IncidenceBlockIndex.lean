/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceEntry

/-!
# Wire assignments and incidence block indices

A row and a column of Lemma D.2 of [OpenAI2026ETH] (p. 56) see the same little-endian
index on the wires of their common block. The bits on all index wires enumerate the
product of the fixed-width index types of the blocks.
Summing a function of the chosen incidences over the valid indices therefore amounts
to summing over one subset of the specified cardinality in each block
(`sum_wireIndices_eq_sum_blockSubsets`).
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.BitString Finset

/-- Reading indices after concatenating the bit chunks in descriptor order recovers
the little-endian index of each chunk, including chunks of width zero. -/
theorem blockIndices_flatMap {α : Type*} (xs : List α) (b : α → Block) (bits : α → List Bool)
    (hlen : ∀ i ∈ xs, (bits i).length = blockWires (b i)) :
    blockIndices (xs.map b) (xs.flatMap bits) = xs.map (lsbValue ∘ bits) := by
  have aux (ys : List α) (h : ∀ i ∈ ys, (bits i).length = blockWires (b i))
      (rest : List Bool) (acc : List ℕ) :
      (ys.map b).foldl indexStep (ys.flatMap bits ++ rest, acc) =
        (rest, acc ++ ys.map (lsbValue ∘ bits)) := by
    induction ys generalizing acc with
    | nil => simp
    | cons i ys ih =>
      simp only [List.map_cons, List.flatMap_cons, List.foldl_cons, indexStep, List.append_assoc,
        ← h i (List.mem_cons_self ..), List.take_left, List.drop_left]
      rw [ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
      simp [Function.comp_def]
  simpa [blockIndices] using congrArg Prod.snd (aux xs hlen [] [])

/-- Read the wires of block `b` in a word on the graph's edges, little-endian. -/
@[expose] def wireIndex (w : ℕ → ℕ) (word : List Bool) (b : ℕ) : ℕ :=
  lsbValue (DescribedNetwork.wordBits word (List.blockRange w b))

/-- Reading a row's ports gives the common block indices in column order. -/
private theorem blockIndices_rowPorts (J : ℕ) (sys : List (List (List ℕ))) (d : List ℕ)
    (g : ℕ) (word : List Bool) :
    blockIndices (rowBlocks J sys d g) (DescribedNetwork.wordBits word (rowPorts J sys d g)) =
      (List.range J).map fun h => wireIndex (blockWidth J sys d) word (g * J + h) := by
  simp only [rowBlocks, rowPorts, DescribedNetwork.wordBits, List.map_flatMap]
  apply blockIndices_flatMap
  intro h hh
  simp [List.blockRange, blockWidth_mul_add (List.mem_range.mp hh), blockWires, width]

/-- Reading a column's ports gives the same block indices in row order. -/
private theorem blockIndices_colPorts (J : ℕ) (sys : List (List (List ℕ))) (d : List ℕ)
    {h : ℕ} (hh : h < J) (word : List Bool) :
    blockIndices (colBlocks J sys d h) (DescribedNetwork.wordBits word (colPorts J sys d h)) =
      (List.range J).map fun g => wireIndex (blockWidth J sys d) word (g * J + h) := by
  simp only [colBlocks, colPorts, DescribedNetwork.wordBits, List.map_flatMap]
  apply blockIndices_flatMap
  intro g _
  simp [List.blockRange, blockWidth_mul_add hh, blockWires, width]

/-- The degree and incidence list at a flattened pair index in the network. -/
@[expose] def incidenceBlock (J : ℕ) (sys : List (List (List ℕ))) (d : List ℕ) (b : ℕ) : Block :=
  ⟨pairInc J sys (b / J) (b % J), d.getD b 0⟩

theorem incidenceBlock_pair {J : ℕ} (sys : List (List (List ℕ))) (d : List ℕ) (g h : Fin J) :
    incidenceBlock J sys d (finProdFinEquiv (g, h)) =
      ⟨pairInc J sys g h, d.getD (g * J + h) 0⟩ := by
  have hJ := Nat.zero_lt_of_lt h.isLt
  simp [incidenceBlock, finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ hJ,
    Nat.div_eq_of_lt h.isLt, Nat.mod_eq_of_lt h.isLt, Nat.add_comm, Nat.mul_comm]

/-- The scope of a flattened block, expressed in the local test coordinates of its descriptor. -/
@[expose] def blockScope (J : ℕ) (sys : List (List (List ℕ))) (b : Fin (J * J)) :
    Finset (ℕ × ℕ) := (pairInc J sys (b.val / J) (b.val % J)).toFinset

theorem blockScope_pair {J : ℕ} (sys : List (List (List ℕ))) (g h : Fin J) :
    blockScope J sys (finProdFinEquiv (g, h)) = (pairInc J sys g h).toFinset := by
  exact congrArg (fun b : Block => b.incidences.toFinset) (incidenceBlock_pair sys [] g h)

theorem blockWires_incidenceBlock (J : ℕ) (sys : List (List (List ℕ))) (d : List ℕ) (b : ℕ) :
    blockWires (incidenceBlock J sys d b) = blockWidth J sys d b := by
  simp only [blockWires, incidenceBlock, blockWidth, width, Nat.div_add_mod' _ _]

theorem rowBlocks_eq_map_fin {J : ℕ} (sys : List (List (List ℕ))) (d : List ℕ) (g : Fin J) :
    rowBlocks J sys d g = (List.finRange J).map fun h =>
      incidenceBlock J sys d (finProdFinEquiv (g, h)) := by
  simp only [rowBlocks, incidenceBlock_pair, ← List.map_coe_finRange_eq_range, List.map_map,
    Function.comp_def]

theorem colBlocks_eq_map_fin {J : ℕ} (sys : List (List (List ℕ))) (d : List ℕ) (h : Fin J) :
    colBlocks J sys d h = (List.finRange J).map fun g =>
      incidenceBlock J sys d (finProdFinEquiv (g, h)) := by
  simp only [colBlocks, incidenceBlock_pair, ← List.map_coe_finRange_eq_range, List.map_map,
    Function.comp_def]

theorem blockIndices_rowPorts_fin {J : ℕ} (sys : List (List (List ℕ))) (d : List ℕ) (g : Fin J)
    (w : List Bool) :
    blockIndices (rowBlocks J sys d g) (DescribedNetwork.wordBits w (rowPorts J sys d g)) =
      (List.finRange J).map fun h => wireIndex (blockWidth J sys d) w (finProdFinEquiv (g, h)) := by
  simp only [blockIndices_rowPorts, ← List.map_coe_finRange_eq_range, List.map_map,
    Function.comp_def, finProdFinEquiv_apply_val, Nat.mul_comm J, Nat.add_comm]

theorem blockIndices_colPorts_fin {J : ℕ} (sys : List (List (List ℕ))) (d : List ℕ) (h : Fin J)
    (w : List Bool) :
    blockIndices (colBlocks J sys d h) (DescribedNetwork.wordBits w (colPorts J sys d h)) =
      (List.finRange J).map fun g => wireIndex (blockWidth J sys d) w (finProdFinEquiv (g, h)) := by
  simp only [blockIndices_colPorts _ _ _ h.isLt, ← List.map_coe_finRange_eq_range, List.map_map,
    Function.comp_def, finProdFinEquiv_apply_val, Nat.mul_comm J, Nat.add_comm]

/-- Validity on two aligned lists tests the binomial capacity of every block. -/
theorem validIndices_map_iff {α : Type*} (xs : List α) (b : α → Block) (r : α → ℕ) :
    validIndices (xs.map b) (xs.map r) ↔
      ∀ i ∈ xs, r i < (b i).incidences.length.choose (b i).selected := by
  simp only [validIndices, List.length_map, decide_true, Bool.true_and, List.all_eq_true,
    decide_eq_true_eq, List.forall_mem_iff_getElem, List.length_zip, min_self, List.getElem_zip,
    List.getElem_map]

/-- The chosen incidences in a group are the union of the subsets named by its block ranks. -/
theorem selected_map_toFinset {α : Type*} [DecidableEq α] (xs : List α) (b : α → Block)
    (r : α → ℕ) :
    (selected (xs.map b) (xs.map r)).toFinset =
      xs.toFinset.biUnion fun i => (selectBlock (b i) (r i)).toFinset := by
  induction xs with
  | nil => simp [selected]
  | cons i xs ih =>
    change ((selectBlock (b i) (r i)) ++ selected (xs.map b) (xs.map r)).toFinset = _
    simp [ih]

/-- On the main wires, the vector read from the contiguous blocks. -/
def wireIndices {B : ℕ} (w : ℕ → ℕ) (x : Fin (List.blockStart w B) → Bool)
    (b : Fin B) : Fin (2 ^ w b) :=
  ⟨wireIndex w (List.ofFn x) b, by
    simpa [wireIndex, DescribedNetwork.wordBits, List.blockRange]
      using lsbValue_lt (DescribedNetwork.wordBits (List.ofFn x) (List.blockRange w b))⟩

theorem wireIndices_val {B : ℕ} (w : ℕ → ℕ) (x : Fin (List.blockStart w B) → Bool)
    (b : Fin B) : (wireIndices w x b).val = wireIndex w (List.ofFn x) b := by
  rfl

/-- The edge bits are in bijection with all tuples of fixed-width block indices. An overlarge
index for the corresponding binomial coefficient is included here and killed by its row. -/
theorem bijective_wireIndices (w : ℕ → ℕ) (B : ℕ) :
    Function.Bijective (wireIndices (B := B) w) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · intro x y h
    funext i
    have hi : i.val ∈ (List.range B).flatMap (List.blockRange w) := by
      rw [List.flatMap_blockRange, List.mem_range]
      exact i.isLt
    obtain ⟨b, hb, hib⟩ := List.mem_flatMap.mp hi
    have he := congrArg Fin.val (congrFun h ⟨b, List.mem_range.mp hb⟩)
    have hw := lsbValue_injective (by simp [DescribedNetwork.wordBits]) he
    simpa using List.map_inj_left.mp hw i.val hib
  · simp only [Fintype.card_pi, Fintype.card_bool, prod_const, card_univ, Fintype.card_fin,
      prod_pow_eq_pow_sum, List.blockStart, List.sum_map_range_eq_sum_range, Finset.sum_range]

private theorem chooseBy_membership {α : Type*} [DecidableEq α] (xs : List α) (S : Finset α) :
    ((xs.zip (xs.map fun x => decide (x ∈ S))).filter (·.2)).map (·.1) =
      xs.filter fun x => decide (x ∈ S) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x ∈ S <;> simp [h, ih]

/-- Every subset of the requested cardinality is selected by a valid combination index.
The order used in the rank is the actual order of the incidence list. -/
private theorem exists_selectBlock (b : Block) (hnd : b.incidences.Nodup) (S : Finset (ℕ × ℕ))
    (hS : S ∈ b.incidences.toFinset.powersetCard b.selected) :
    ∃ r < b.incidences.length.choose b.selected, (selectBlock b r).toFinset = S := by
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hS
  let bits := b.incidences.map fun x => decide (x ∈ S)
  have he : b.incidences.toFinset.filter (· ∈ S) = S := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hsub h, h⟩⟩
  have hc : bits.count true = b.selected := by
    simpa [bits, List.count_eq_countP, List.countP_map, Function.comp_def,
      ← hnd.card_eq_countP, he] using hcard
  have hl : bits.length = b.incidences.length := by simp [bits]
  refine ⟨rankCombination bits, by simpa [hl, hc] using rankCombination_lt_choose bits, ?_⟩
  have hu := unrankCombination_rankCombination bits
  rw [hc, hl] at hu
  rw [selectBlock, hu, chooseBy_membership, List.toFinset_filter]
  simpa using he

private theorem selectBlock_mem_powersetCard (b : Block) (hnd : b.incidences.Nodup)
    (r : Fin (b.incidences.length.choose b.selected)) :
    (selectBlock b r).toFinset ∈ b.incidences.toFinset.powersetCard b.selected := by
  let w := unrankCombination b.incidences.length b.selected r.val
  have hl : w.length = b.incidences.length := length_unrankCombination ..
  have hs : (selectBlock b r).Sublist b.incidences := by
    have hs := selected_sublist [b] [r.val]
    simpa [selected] using hs
  apply mem_powersetCard.mpr
  refine ⟨fun x hx => List.mem_toFinset.mpr (hs.subset (List.mem_toFinset.mp hx)), ?_⟩
  rw [List.toFinset_card_of_nodup (hs.nodup hnd)]
  change (List.map Prod.fst (List.filter Prod.snd (b.incidences.zip w))).length = _
  rw [List.length_map]
  have hc := count_true_unrankCombination r.isLt
  change w.count true = b.selected at hc
  rw [List.count_eq_countP, ← List.map_snd_zip hl.le] at hc
  rw [← List.countP_eq_length_filter]
  simpa [List.countP_map, Function.comp_def] using hc

/-- The valid ranks identify exactly the subsets of the block of the specified size,
with no multiplicity. The forward map uses the same `selectBlock` as the row and column. -/
noncomputable def blockSubsetEquiv (b : Block) (hnd : b.incidences.Nodup) :
    Fin (b.incidences.length.choose b.selected) ≃
      ↥(b.incidences.toFinset.powersetCard b.selected) :=
  let choose (r : Fin (b.incidences.length.choose b.selected)) :
      ↥(b.incidences.toFinset.powersetCard b.selected) :=
    ⟨(selectBlock b r).toFinset, selectBlock_mem_powersetCard b hnd r⟩
  Equiv.ofBijective choose <|
    (Fintype.bijective_iff_surjective_and_card choose).mpr
      ⟨fun S => by
        obtain ⟨r, hr, he⟩ := exists_selectBlock b hnd S S.property
        exact ⟨⟨r, hr⟩, Subtype.ext he⟩,
       by simp [Fintype.card_coe, card_powersetCard, List.toFinset_card_of_nodup hnd]⟩

@[simp] theorem coe_blockSubsetEquiv (b : Block) (hnd : b.incidences.Nodup)
    (r : Fin (b.incidences.length.choose b.selected)) :
    (blockSubsetEquiv b hnd r).val = (selectBlock b r).toFinset := by
  rfl

/-- Reindex the sum over the main Boolean edge assignments by a choice of a size-`d`
subset in every block. Assignments outside a binomial range have zero weight. -/
theorem sum_wireIndices_eq_sum_blockSubsets {R : Type*} [AddCommMonoid R] (B : ℕ)
    (blocks : ℕ → Block) (w : ℕ → ℕ) (hnd : ∀ b : Fin B, (blocks b).incidences.Nodup)
    (hcap : ∀ b : Fin B, (blocks b).incidences.length.choose (blocks b).selected ≤ 2 ^ w b)
    (f : (Fin B → Finset (ℕ × ℕ)) → R) :
    (∑ x : Fin (List.blockStart w B) → Bool,
      if ∀ b : Fin B,
          (wireIndices w x b).val < (blocks b).incidences.length.choose (blocks b).selected then
        f (fun b => (selectBlock (blocks b) (wireIndices w x b)).toFinset) else 0) =
      ∑ S : (b : Fin B) → ↥((blocks b).incidences.toFinset.powersetCard (blocks b).selected),
        f (fun b => (S b).val) := by
  classical
  let cap (b : Fin B) := (blocks b).incidences.length.choose (blocks b).selected
  let good (r : (b : Fin B) → Fin (2 ^ w b)) := ∀ b, (r b).val < cap b
  let value (r : (b : Fin B) → Fin (2 ^ w b)) := f fun b => (selectBlock (blocks b) (r b)).toFinset
  have hreindex := (Equiv.ofBijective _ (bijective_wireIndices w B)).sum_comp
    (fun r => if good r then value r else 0)
  refine hreindex.trans ?_
  let narrow (b : Fin B) : {i : Fin (2 ^ w b) // i.val < cap b} ≃ Fin (cap b) :=
    { toFun := fun i => ⟨i.val.val, i.property⟩
      invFun := fun i => ⟨i.castLE (hcap b), i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := (Equiv.subtypePiEquivPi
    (p := fun (b : Fin B) (i : Fin (2 ^ w b)) => i.val < cap b)).trans
    (Equiv.piCongrRight fun b => (narrow b).trans (blockSubsetEquiv (blocks b) (hnd b)))
  rw [← sum_filter, sum_subtype _ (p := good) (by simp)]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end Cslib.Circuits.Frontier.IncidenceNetwork
