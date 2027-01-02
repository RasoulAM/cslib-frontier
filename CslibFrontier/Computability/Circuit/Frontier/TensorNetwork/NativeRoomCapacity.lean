/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeDecidingLeaves
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDartGrowth

/-!
# A numerical word bound for the levels of a shrinking block

`NativeBlock.Room` asks that the deciding arithmetic and the paired-dart envelope of every
level of a block fit in the word size, at the cursor that the preceding levels reach. This
file gives one number, `NativeBlock.roomBound`, that fits in the word size exactly when
`NativeBlock.Room` holds. For
blocks with at least one base it is at most the cursor's base plus a constant times the mass
of the block: the number of bases, times `2 ^ suffix`, times the square of the width bound
plus one. The constant depends only on the grid, the port width and the degrees.

## Main definitions

* `NativeBlock.roomBound`: the largest word that `NativeBlock.Room` asks to fit.

## Main results

* `NativeBlock.fits_roomBound_iff`: `roomBound` fits in the word size exactly when
  `NativeBlock.Room` holds.
* `NativeBlock.two_pow_laneBits_le_roomBound`: `roomBound` bounds the lane span of the block.
* `NativeBlock.exists_roomBound_le`: for fixed grid, port width and degrees, `roomBound` is at
  most the cursor's base plus a constant times the mass of the block, when the block has at
  least one base.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM Geometry ShrinkVertexStep

variable {K : Type}

/-- The largest of the three admission and layout words of `NativeDecidingGraph.Arithmetic`
and the paired-dart envelope of one level. -/
private def levelBound (S : ShrinkGrid K) (n j r out R base : ℕ) : ℕ :=
  max (max (31 * S.rate.den * (82 * ((R + 1) * S.fieldFactor) ^ 2) +
        80 * (-S.rate.num).toNat * (4 * R ^ 2))
      (80 * S.rate.num.toNat * (4 * R ^ 2) + 80 * S.rate.den * S.allowance))
    (max (bundleCount n j r * (3 * quarter (2 ^ j)) * (41 * ((R + 1) * S.fieldFactor) ^ 2))
      (NativePairedDarts.wordEnvelope n j r out (arena n j r out base).rankBase))

private theorem levelBound_fits_iff {S : ShrinkGrid K} {w n j r out R base : ℕ} :
    Fits w (levelBound S n j r out R base) ↔
      NativeDecidingGraph.Arithmetic S w n j r R ∧
        Fits w (NativePairedDarts.wordEnvelope n j r out (arena n j r out base).rankBase) := by
  simp only [Fits, levelBound, max_lt_iff]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, b, c⟩, d⟩, fun ⟨⟨a, b, c⟩, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

/-- The largest word that `Room S w port suffix js n j c` asks to fit: the maximum of the
deciding arithmetic and the paired-dart envelope over the levels of the block. -/
def roomBound (S : ShrinkGrid K) (port suffix : ℕ) : List ℕ → ℕ → ℕ → Cursor → ℕ
  | [], n, j, c => levelBound S n j (port + suffix) (2 ^ port) c.widthBound c.base
  | next :: js, n, j, c =>
    max (levelBound S n j (shrinkBits next (laneBits port suffix js)) (2 ^ next) c.widthBound
        c.base)
      (roomBound S port suffix js (n * 2 ^ tagBits (2 ^ j)) next
        (advance S.fieldFactor c n j next (laneBits port suffix js)))

/-- `roomBound` fits in `w` bits exactly when `Room S w port suffix js n j c` holds. -/
theorem fits_roomBound_iff {S : ShrinkGrid K} {w port suffix : ℕ} {js : List ℕ} {n j : ℕ}
    {c : Cursor} : Fits w (roomBound S port suffix js n j c) ↔ Room S w port suffix js n j c := by
  induction js generalizing n j c with
  | nil => exact levelBound_fits_iff
  | cons next js ih =>
    change max _ _ < _ ↔ _
    rw [max_lt_iff]
    exact ⟨fun ⟨h, t⟩ => ⟨(levelBound_fits_iff.mp h).1, (levelBound_fits_iff.mp h).2, ih.mp t⟩,
      fun ⟨a, e, t⟩ => ⟨levelBound_fits_iff.mpr ⟨a, e⟩, ih.mpr t⟩⟩

/-- The lane span `2 ^ laneBits port suffix (j :: js)` of the block is a word of its first
level's paired-dart envelope, so `roomBound` bounds it, whatever the number of bases. -/
theorem two_pow_laneBits_le_roomBound (S : ShrinkGrid K) (port suffix : ℕ) (js : List ℕ)
    (n j : ℕ) (c : Cursor) :
    2 ^ laneBits port suffix (j :: js) ≤ roomBound S port suffix js n j c := by
  have level (r out : ℕ) : 2 ^ shrinkBits j r ≤ levelBound S n j r out c.widthBound c.base := by
    refine le_max_of_le_right (le_max_of_le_right ?_)
    simp only [NativePairedDarts.wordEnvelope]
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  cases js with
  | nil => exact level _ _
  | cons next js => exact le_max_of_le_left (level _ _)

/-- For `0 < n`, one level's words are at most its base plus a constant times
`n * 2 ^ r * (R + 1) ^ 2`. -/
private theorem exists_levelBound_le (S : ShrinkGrid K) (j out : ℕ) :
    ∃ A, ∀ n r R base, 0 < n →
      levelBound S n j r out R base ≤ base + n * 2 ^ r * (R + 1) ^ 2 * A := by
  let f := S.fieldFactor
  let a := ArenaSetup.scales j out
  let e₁ := 31 * S.rate.den * (82 * f ^ 2) + 80 * (-S.rate.num).toNat * 4
  let e₂ := 80 * S.rate.num.toNat * 4 + 80 * S.rate.den * S.allowance
  let e₃ := a.motifs * (41 * f ^ 2)
  let e₄ := NativePairedDarts.wordEnvelope 1 j 0 out (arena 1 j 0 out 0).rankBase
  refine ⟨e₁ + e₂ + e₃ + e₄, fun n r R base pos => ?_⟩
  have motifs : bundleCount n j r * (3 * quarter (2 ^ j)) = n * 2 ^ r * a.motifs := by
    change (arena n j r out base).motifs = _
    rw [← ArenaSetup.layout_eq]
    rfl
  have envelope := pairedDartEnvelope_le n j r out base pos
  generalize hM : n * 2 ^ r * (R + 1) ^ 2 = M
  have vol : 1 ≤ n * 2 ^ r := Nat.mul_pos pos (Nat.two_pow_pos r)
  have sq : 1 ≤ (R + 1) ^ 2 := Nat.one_le_pow _ _ R.succ_pos
  have square : (R + 1) ^ 2 ≤ M := hM ▸ Nat.le_mul_of_pos_left _ vol
  have lift : R ^ 2 ≤ M := (Nat.pow_le_pow_left R.le_succ 2).trans square
  have fixed : S.allowance ≤ M * S.allowance :=
    Nat.le_mul_of_pos_left _ (hM ▸ Nat.mul_le_mul vol sq)
  have key {x e : ℕ} (hx : x ≤ M * e) (he : e ≤ e₁ + e₂ + e₃ + e₄) :
      x ≤ base + M * (e₁ + e₂ + e₃ + e₄) :=
    hx.trans ((Nat.mul_le_mul_left M he).trans (Nat.le_add_left ..))
  simp only [levelBound, motifs, mul_pow]
  refine max_le (max_le (key (e := e₁) ?_ (by omega)) (key (e := e₂) ?_ (by omega)))
    (max_le (key (e := e₃) (le_of_eq (by rw [← hM]; ring)) (by omega)) ?_)
  · calc
      _ ≤ 31 * S.rate.den * (82 * (M * f ^ 2)) + 80 * (-S.rate.num).toNat * (4 * M) := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 80 * S.rate.num.toNat * (4 * M) + 80 * S.rate.den * (M * S.allowance) := by gcongr
      _ = _ := by ring
  · refine envelope.trans (Nat.add_le_add_left (Nat.mul_le_mul ?_ (by omega)) _)
    exact hM ▸ Nat.le_mul_of_pos_right _ sq

/-- For `0 < n`, the width array of the terminal arena of a block starts at most a constant
times `n * 2 ^ suffix` words after the block's base. -/
private theorem exists_finalArena_widths_le (port : ℕ) (js : List ℕ) (j : ℕ) :
    ∃ B, ∀ suffix n base, 0 < n →
      (TerminalArena.finalArena port suffix js n j base).widths ≤ base + n * 2 ^ suffix * B := by
  let p := TerminalArena.plan port js j
  refine ⟨p.volume + p.perNode + p.fixed + 18 +
    p.nodes * 2 ^ port * (ArenaSetup.scales p.degree (2 ^ port)).widths,
    fun suffix n base pos => ?_⟩
  rw [TerminalArena.finalArena_eq, ← ArenaSetup.layout_eq]
  have vol : n ≤ n * 2 ^ suffix := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos suffix)
  have one : 1 ≤ n * 2 ^ suffix := pos.trans_le vol
  simp only [ArenaSetup.layout, TerminalArena.Plan.base, pow_add]
  nlinarith [Nat.zero_le p.perNode, Nat.zero_le (p.fixed + 18)]

/-- For a fixed grid, port width, degrees and first degree there is a constant `C` such that,
for every suffix, every `0 < n` and every cursor `c`, `roomBound` is at most `c.base` plus `C`
times the mass `n * 2 ^ suffix * (c.widthBound + 1) ^ 2` of the block. -/
theorem exists_roomBound_le (S : ShrinkGrid K) (port : ℕ) (js : List ℕ) (j : ℕ) :
    ∃ C, ∀ suffix n c, 0 < n →
      roomBound S port suffix js n j c ≤
        c.base + n * 2 ^ suffix * (c.widthBound + 1) ^ 2 * C := by
  induction js generalizing j with
  | nil =>
    obtain ⟨A, hA⟩ := exists_levelBound_le S j (2 ^ port)
    refine ⟨2 ^ port * A, fun suffix n c pos => (hA n _ _ _ pos).trans_eq ?_⟩
    rw [pow_add]
    ring
  | cons next js ih =>
    obtain ⟨C, hC⟩ := ih next
    obtain ⟨A, hA⟩ := exists_levelBound_le S j (2 ^ next)
    obtain ⟨B, hB⟩ := exists_finalArena_widths_le port (next :: js) j
    let f := S.fieldFactor
    refine ⟨2 ^ laneBits port 0 (next :: js) * A + B + 2 ^ tagBits (2 ^ j) * (f + 1) ^ 2 * C,
      fun suffix n c pos => max_le ?_ ?_⟩
    · refine (hA n _ _ _ pos).trans ?_
      change _ + n * 2 ^ laneBits port suffix (next :: js) * _ * _ ≤ _
      calc
        _ = c.base + n * 2 ^ suffix * (c.widthBound + 1) ^ 2 *
            (2 ^ laneBits port 0 (next :: js) * A) := by rw [laneBits_eq, pow_add]; ring
        _ ≤ _ := by rw [Nat.mul_add, Nat.mul_add]; omega
    · let d := advance f c n j next (laneBits port suffix js)
      have base : d.base ≤ c.base + n * 2 ^ suffix * B :=
        (TerminalArena.final_layout port suffix js _ next d.base).2.2.trans (hB suffix n _ pos)
      have width : d.widthBound + 1 ≤ (c.widthBound + 1) * (f + 1) := by
        change (c.widthBound + 1) * f + 1 ≤ _
        rw [Nat.mul_succ]
        omega
      have sq : 1 ≤ (c.widthBound + 1) ^ 2 := Nat.one_le_pow _ _ c.widthBound.succ_pos
      have mass : n * 2 ^ tagBits (2 ^ j) * 2 ^ suffix * (d.widthBound + 1) ^ 2 * C ≤
          n * 2 ^ suffix * (c.widthBound + 1) ^ 2 * (2 ^ tagBits (2 ^ j) * (f + 1) ^ 2 * C) :=
        calc
          _ ≤ n * 2 ^ tagBits (2 ^ j) * 2 ^ suffix * ((c.widthBound + 1) * (f + 1)) ^ 2 * C := by
            gcongr
          _ = _ := by ring
      have arena : n * 2 ^ suffix * B ≤ n * 2 ^ suffix * (c.widthBound + 1) ^ 2 * B :=
        Nat.mul_le_mul_right B (Nat.le_mul_of_pos_right _ sq)
      refine (hC suffix _ d (Nat.mul_pos pos (Nat.two_pow_pos _))).trans ?_
      rw [Nat.mul_add, Nat.mul_add]
      omega

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
