/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.CompactOrbitHeadBounds
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SelectedCopyCounts

/-!
# Growth of the compact head with the number of blocks

Main bounds the parts of the compact local head of a summand of `t` blocks by counts that depend
on `t`: the leaves and the nodes of its bundle
(`iterLeafCountBound`, `iterOpsCountBound`), the local maps at a terminal position
(`blocksMapCountBound`), the union halo (`unionLengthBound`), the copies of the local maps
(`BlockTables.localCopyBound`) and the encoding of the head (`BlockTables.compactHeadSizeBound`).
This file bounds each count by a constant of the tables times a fixed power of `b ^ t`, and for
the last three counts a factor of the public width `Wd`.

At block `k`, the counts of leaves, nodes and maps add at most `divisor js ^ k` times a constant,
and the node count one more node, so they are at most a constant times `b ^ t` for every `b ≥ 2`
with `divisor js ≤ b`. For the other three counts, `b` is `BlockTables.growthBase`, the largest of
the field growth, the per-block halo factor and the record amplification of one block. Up to
constants, the bounds are `(growthBase ^ t) ^ 3 * S` for the union halo,
`(growthBase ^ t) ^ 2 * (Wd + 1)` for the copies and `(growthBase ^ t) ^ 7 * S ^ 4` for the
encoding of the head, where `S = Wd.size + t + 1` counts the bits of `Wd` and the blocks. The
constant of the head is `65000 * C ^ 5` for `C = BlockTables.compactHeadGrowthCoeff`.

## Main definitions

* `BlockTables.growthBase`: the base of the tables.
* `BlockTables.compactHeadGrowthCoeff`: the constant of the tables in the bound on the head.

## Main results

* `iterLeafCountBound_le_mul_pow`, `iterOpsCountBound_le_mul_pow` and
  `blocksMapCountBound_le_mul_pow`: the counts of leaves, nodes and local maps.
* `BlockTables.unionLengthBound_le`: the union halo bound.
* `BlockTables.localCopyBound_le`: the bound on the copies of the local maps.
* `BlockTables.compactHeadSizeBound_le`: the size factor of the compact head.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open PlacementTable.NativeBlock

/-! ### Counts that add a geometric batch per block -/

/-- A count that starts at most at `c` and adds at most `b ^ k * c` at step `k` stays at most
`c * b ^ n`, when `2 ≤ b`. -/
private theorem le_mul_pow_of_le_add {f : ℕ → ℕ} {c b : ℕ} (hb : 2 ≤ b) (h₀ : f 0 ≤ c)
    (step : ∀ k, f (k + 1) ≤ f k + b ^ k * c) (n : ℕ) : f n ≤ c * b ^ n := by
  induction n with
  | zero => simpa using h₀
  | succ n ih =>
    refine ((step n).trans (Nat.add_le_add_right ih _)).trans ?_
    rw [mul_comm (b ^ n) c, ← mul_two, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul_left _ hb

variable {js : List ℕ} {b : ℕ}

/-- **Geometric growth of the leaf count bound.** The bound `iterLeafCountBound js t` on the leaves
of the bundle of `t` blocks is at most `(blockLeafCountBound js + 1) * b ^ t`, for every `b ≥ 2`
with `divisor js ≤ b`. -/
theorem iterLeafCountBound_le_mul_pow (hb : 2 ≤ b) (hd : divisor js ≤ b) (t : ℕ) :
    iterLeafCountBound js t ≤ (blockLeafCountBound js + 1) * b ^ t :=
  le_mul_pow_of_le_add hb (by simp [iterLeafCountBound]) (fun k => by
    rw [iterLeafCountBound, add_comm]
    exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.pow_le_pow_left hd k) (Nat.le_succ _)) _) t

/-- **Geometric growth of the node count bound.** The bound `iterOpsCountBound js t` on the nodes of
the bundle of `t` blocks is at most `(blockOpsCountBound js + 1) * b ^ t`, for every `b ≥ 2` with
`divisor js ≤ b`. -/
theorem iterOpsCountBound_le_mul_pow (hb : 2 ≤ b) (hd : divisor js ≤ b) (t : ℕ) :
    iterOpsCountBound js t ≤ (blockOpsCountBound js + 1) * b ^ t :=
  le_mul_pow_of_le_add hb (by simp [iterOpsCountBound]) (fun k => by
    have h := Nat.mul_le_mul_right (blockOpsCountBound js) (Nat.pow_le_pow_left hd k)
    have := Nat.one_le_pow k b (by omega)
    rw [iterOpsCountBound, Nat.mul_add, Nat.mul_one]
    omega) t

/-- **Geometric growth of the map count bound.** The bound `blocksMapCountBound js t` on the local
maps at a terminal position of `t` blocks is at most `(1 + shrinksMapCountBound js) * b ^ t`, for
every `b ≥ 2` with `divisor js ≤ b`. -/
theorem blocksMapCountBound_le_mul_pow (hb : 2 ≤ b) (hd : divisor js ≤ b) (t : ℕ) :
    blocksMapCountBound js t ≤ (1 + shrinksMapCountBound js) * b ^ t :=
  le_mul_pow_of_le_add hb (by simp [blocksMapCountBound]) (fun k => by
    rw [blocksMapCountBound]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hd k)) _) t

/-- Each shrinking step at least doubles the position divisor. -/
private theorem two_pow_length_le_divisor : ∀ js : List ℕ, 2 ^ js.length ≤ divisor js
  | [] => le_rfl
  | j :: js => by
    rw [List.length_cons, pow_succ, divisor, mul_comm]
    exact Nat.mul_le_mul ((Nat.le_self_pow (by omega) 2).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos j))) (two_pow_length_le_divisor js)

/-- The bits of a tape word, `stageBits g Wd + t * Nat.clog 2 (g + 1)`, are at most
`Nat.clog 2 (g + 1) + 1` times the bits of `Wd` and `t`. -/
private theorem stageBits_add_le (g Wd t : ℕ) :
    stageBits g Wd + t * Nat.clog 2 (g + 1) ≤ (Nat.clog 2 (g + 1) + 1) * (Wd.size + t + 1) := by
  have h : Nat.clog 2 (Wd + 1) ≤ Wd.size := Nat.clog_le_of_le_pow (Nat.lt_size_self Wd)
  unfold stageBits
  nlinarith

namespace BlockTables

variable {K D : Type} [Fintype D] (B : BlockTables K D)

/-! ### The base of the tables -/

/-- **The growth base of the tables**: the largest of the field growth `B.fieldGrowth`, the
per-block halo factor `B.iterationFactor` and the record amplification `B.blockRecordFactor` of
one block. -/
@[expose] def growthBase : ℕ :=
  max B.fieldGrowth (max B.iterationFactor B.blockRecordFactor)

private theorem iterationFactor_le_growthBase : B.iterationFactor ≤ B.growthBase :=
  (le_max_left ..).trans (le_max_right ..)

private theorem two_le_growthBase : 2 ≤ B.growthBase :=
  B.two_le_iterationFactor.trans B.iterationFactor_le_growthBase

private theorem divisor_le_growthBase : divisor B.degrees ≤ B.growthBase :=
  B.divisor_le_iterationFactor.trans B.iterationFactor_le_growthBase

private theorem one_le_growthBase_pow (t : ℕ) : 1 ≤ B.growthBase ^ t :=
  Nat.one_le_pow t _ (Nat.zero_lt_two.trans_le B.two_le_growthBase)

/-- The number `t` of blocks is below `B.growthBase ^ t`. -/
private theorem lt_growthBase_pow (t : ℕ) : t < B.growthBase ^ t :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left B.two_le_growthBase t)

/-! ### The union halo and the copies -/

/-- **Growth of the union halo bound.** The union halo bound of `t` blocks at field growth `g`
and public width `Wd` is at most a constant of the tables and `g` times `(B.growthBase ^ t) ^ 3`
and the bits `Wd.size + t + 1`. -/
theorem unionLengthBound_le (g t Wd : ℕ) :
    unionLengthBound B g t Wd ≤
      blockRowFactor B.port B.degrees * (8 + 2 ^ B.port * Fintype.card D) *
        (Nat.clog 2 (g + 1) + 1) * (B.growthBase ^ t) ^ 3 * (Wd.size + t + 1) := by
  have hlay : 2 ^ (t * B.degrees.length) ≤ B.growthBase ^ t := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left ((two_pow_length_le_divisor _).trans B.divisor_le_growthBase) t
  have hit : B.iterationFactor ^ t ≤ B.growthBase ^ t :=
    Nat.pow_le_pow_left B.iterationFactor_le_growthBase t
  have ht := (B.lt_growthBase_pow t).le
  have hS := stageBits_add_le g Wd t
  unfold unionLengthBound
  calc
    _ ≤ B.growthBase ^ t * (B.growthBase ^ t * blockRowFactor B.port B.degrees *
          B.growthBase ^ t * (8 + 2 ^ B.port * Fintype.card D) *
          ((Nat.clog 2 (g + 1) + 1) * (Wd.size + t + 1))) := by gcongr
    _ = _ := by ring

/-- **Growth of the copy bound.** The bound `B.localCopyBound t Wd` on every claim coordinate of a
selected iteration of `t` blocks is at most `2 * (1 + shrinksMapCountBound B.degrees)` times
`(B.growthBase ^ t) ^ 2 * (Wd + 1)`. -/
theorem localCopyBound_le (t Wd : ℕ) :
    B.localCopyBound t Wd ≤
      2 * (1 + shrinksMapCountBound B.degrees) * (B.growthBase ^ t) ^ 2 * (Wd + 1) := by
  have hmap := blocksMapCountBound_le_mul_pow B.two_le_growthBase B.divisor_le_growthBase t
  have hfg : B.fieldGrowth ^ t ≤ B.growthBase ^ t := Nat.pow_le_pow_left (le_max_left ..) t
  have hA := B.one_le_growthBase_pow t
  have h1 : B.fieldGrowth ^ t * (Wd + 1) + 1 ≤ 2 * (B.growthBase ^ t * (Wd + 1)) := by
    rw [two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hfg) (Nat.mul_pos hA (Nat.succ_pos Wd))
  calc
    _ ≤ (1 + shrinksMapCountBound B.degrees) * B.growthBase ^ t *
          (2 * (B.growthBase ^ t * (Wd + 1))) := by
      unfold localCopyBound
      gcongr
    _ = _ := by ring

/-! ### The compact head -/

/-- **The constant of the size of a compact head**: the largest of the register count constant
`1 + 5 * Q + (blockLeafCountBound B.degrees + 1) * blocksMaxRegCount B + 6 * 2 ^ headD`, where
`Q` is the constant of the quantity list, the operation count constant
`blockOpsCountBound B.degrees + 1`, the constant of `unionLengthBound_le` at the field growth, and
the caps `qtyConstBound`, `qtyListBound` and `blocksMaxL` of the tables. -/
def compactHeadGrowthCoeff : ℕ :=
  max (1 + 5 * ((8 + 2 ^ B.port * Fintype.card D) * blockRowFactor B.port B.degrees +
        (B.degrees.length + 1)) +
      (blockLeafCountBound B.degrees + 1) * blocksMaxRegCount B + 6 * 2 ^ B.degrees.headD B.port)
    (max (blockOpsCountBound B.degrees + 1)
      (max (blockRowFactor B.port B.degrees * (8 + 2 ^ B.port * Fintype.card D) *
          (Nat.clog 2 (B.fieldGrowth + 1) + 1))
        (max (qtyConstBound B) (max (qtyListBound B) (blocksMaxL B)))))

/-- The quantity list bound of `t` blocks is at most a constant times `(B.growthBase ^ t) ^ 2`. -/
private theorem qtyListLenBound_le (t : ℕ) :
    qtyListLenBound B t ≤ ((8 + 2 ^ B.port * Fintype.card D) * blockRowFactor B.port B.degrees +
      (B.degrees.length + 1)) * (B.growthBase ^ t) ^ 2 := by
  have hit : B.iterationFactor ^ t ≤ B.growthBase ^ t :=
    Nat.pow_le_pow_left B.iterationFactor_le_growthBase t
  have ht := B.lt_growthBase_pow t
  unfold qtyListLenBound
  calc
    _ ≤ (8 + 2 ^ B.port * Fintype.card D) *
          (B.growthBase ^ t * blockRowFactor B.port B.degrees * B.growthBase ^ t) +
        B.growthBase ^ t * (B.degrees.length + 1) * B.growthBase ^ t := by
      gcongr
      omega
    _ = _ := by ring

/-- The register count bound of the head of `t` blocks is at most a constant times
`(B.growthBase ^ t) ^ 2`. -/
private theorem compactHeadRegLenBound_le (t : ℕ) :
    compactHeadRegLenBound B t ≤ (1 + 5 * ((8 + 2 ^ B.port * Fintype.card D) *
        blockRowFactor B.port B.degrees + (B.degrees.length + 1)) +
      (blockLeafCountBound B.degrees + 1) * blocksMaxRegCount B +
        6 * 2 ^ B.degrees.headD B.port) * (B.growthBase ^ t) ^ 2 := by
  have hA2 : 1 ≤ (B.growthBase ^ t) ^ 2 := Nat.one_le_pow _ _ (B.one_le_growthBase_pow t)
  have hleaf := (iterLeafCountBound_le_mul_pow B.two_le_growthBase B.divisor_le_growthBase t).trans
    (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) (B.growthBase ^ t)))
  refine (show compactHeadRegLenBound B t ≤ (B.growthBase ^ t) ^ 2 +
      5 * (((8 + 2 ^ B.port * Fintype.card D) * blockRowFactor B.port B.degrees +
        (B.degrees.length + 1)) * (B.growthBase ^ t) ^ 2) +
      (blockLeafCountBound B.degrees + 1) * (B.growthBase ^ t) ^ 2 * blocksMaxRegCount B +
      6 * 2 ^ B.degrees.headD B.port * (B.growthBase ^ t) ^ 2 by
    unfold compactHeadRegLenBound
    gcongr ?_ + 5 * ?_ + ?_ * _ + ?_
    · exact B.qtyListLenBound_le t
    · exact Nat.le_mul_of_pos_right _ hA2).trans_eq (by ring)

/-- The size formula of a compact head at `R ≤ X` registers, `O ≤ P` operations, constants `M ≤ Y`
and lists `L ≤ Z`, with `Z ≤ Y` and `X ≤ P * Z ^ 2`, is at most `65000 * P * Z ^ 3 * Y`. -/
private theorem compactHeadSize_le {P X Y Z R O M L : ℕ} (hp : 1 ≤ P) (hz : 1 ≤ Z) (hzy : Z ≤ Y)
    (hxp : X ≤ P * Z ^ 2) (hr : R ≤ X) (ho : O ≤ P) (hm : M ≤ Y) (hl : L ≤ Z) :
    2 * (R * (2 * (2 * (L * (2 * M + 1)) + 5 * M + 16) + 1)) + 1 +
        O * (2 * Recipe.compactOpEncBound M L + 1) ≤ 65000 * P * Z ^ 3 * Y := by
  unfold Recipe.compactOpEncBound
  have hy : 1 ≤ Y := hz.trans hzy
  have hzy1 : 1 ≤ Z * Y := Nat.mul_pos hz hy
  have hreg : 2 * (2 * (L * (2 * M + 1)) + 5 * M + 16) + 1 ≤ 55 * (Z * Y) :=
    le_trans (show _ ≤ 2 * (2 * (Z * (2 * Y + 1)) + 5 * Y + 16) + 1 by gcongr)
      (by nlinarith)
  have hz3 : 1 ≤ Z ^ 3 * Y := Nat.mul_pos (Nat.one_le_pow 3 Z hz) hy
  have hop : 2 * (2000 * (L + 1) ^ 3 * (M + 1)) + 1 ≤ 64001 * (Z ^ 3 * Y) :=
    le_trans (show _ ≤ 2 * (2000 * (2 * Z) ^ 3 * (2 * Y)) + 1 by gcongr <;> omega)
      (by nlinarith)
  have hxzy : X * (Z * Y) ≤ P * Z ^ 3 * Y :=
    (Nat.mul_le_mul_right _ hxp).trans_eq (by ring)
  have hpz : 1 ≤ P * Z ^ 3 * Y := Nat.mul_pos (Nat.mul_pos hp (Nat.one_le_pow 3 Z hz)) hy
  calc
    _ ≤ 2 * (X * (55 * (Z * Y))) + 1 + P * (64001 * (Z ^ 3 * Y)) := by gcongr
    _ ≤ 65000 * P * Z ^ 3 * Y := by nlinarith

/-- **Growth of the size factor of a compact head.** The size factor `compactHeadSizeBound B t Wd`
of the compact head of `t` blocks at public width `Wd` is at most
`65000 * B.compactHeadGrowthCoeff ^ 5 * (B.growthBase ^ t) ^ 7 * (Wd.size + t + 1) ^ 4`. -/
theorem compactHeadSizeBound_le (t Wd : ℕ) :
    compactHeadSizeBound B t Wd ≤
      65000 * B.compactHeadGrowthCoeff ^ 5 * (B.growthBase ^ t) ^ 7 * (Wd.size + t + 1) ^ 4 := by
  set A := B.growthBase ^ t
  set C := B.compactHeadGrowthCoeff
  set S := Wd.size + t + 1
  have hC : B.compactHeadGrowthCoeff ≤ C := le_rfl
  simp only [compactHeadGrowthCoeff, max_le_iff] at hC
  obtain ⟨hreg, hops, hunion, hqty, hlist, hmax⟩ := hC
  have hA1 : 1 ≤ A := B.one_le_growthBase_pow t
  have hc : 1 ≤ C := le_trans (by omega) hreg
  have hS : 1 ≤ S := Nat.succ_pos _
  have hcA : C ≤ C * A := Nat.le_mul_of_pos_right _ hA1
  have hP : C * A ≤ C * A * S := Nat.le_mul_of_pos_right _ hS
  have hZY : C * A * S ≤ C * A ^ 3 * S :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) A))
  have hr : compactHeadRegLenBound B t ≤ C * A ^ 2 :=
    (B.compactHeadRegLenBound_le t).trans (Nat.mul_le_mul_right _ hreg)
  have hRY : C * A ^ 2 ≤ C * A ^ 3 * S :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA1 (by decide))).trans
      (Nat.le_mul_of_pos_right _ hS)
  have hbrZ : B.blockRecordFactor ^ t ≤ C * A * S :=
    (Nat.pow_le_pow_left ((le_max_right ..).trans (le_max_right ..)) t).trans
      ((Nat.le_mul_of_pos_left _ hc).trans hP)
  have hu : unionLengthBound B B.fieldGrowth t Wd ≤ C * A ^ 3 * S :=
    (B.unionLengthBound_le B.fieldGrowth t Wd).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hunion))
  have hgb : Nat.clog 2 (B.fieldGrowth + 1) + 1 ≤ C :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.le_add_left 1 _) (by omega))).trans hunion
  have hl : stageBits B.fieldGrowth Wd + t * Nat.clog 2 (B.fieldGrowth + 1) ≤ C * A * S :=
    (stageBits_add_le B.fieldGrowth Wd t).trans (Nat.mul_le_mul_right S (hgb.trans hcA))
  have hCZ : C ≤ C * A * S := hcA.trans hP
  have hxp : C * A ^ 2 ≤ C * A * (C * A * S) ^ 2 := by
    nlinarith [Nat.mul_pos (Nat.mul_pos hc hS) hS]
  refine (compactHeadSize_le (Nat.mul_pos hc hA1) (hc.trans hCZ) hZY hxp hr
    ((iterOpsCountBound_le_mul_pow B.two_le_growthBase B.divisor_le_growthBase t).trans
      (Nat.mul_le_mul_right _ hops))
    (by
      simp only [compactHeadConstBound, max_le_iff]
      exact ⟨hr.trans hRY, hu, (hqty.trans hCZ).trans hZY, hbrZ.trans hZY⟩)
    (by
      simp only [compactHeadListBound, max_le_iff]
      exact ⟨hl, hlist.trans hCZ, hmax.trans hCZ, hbrZ⟩)).trans_eq (by ring)

end BlockTables

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
