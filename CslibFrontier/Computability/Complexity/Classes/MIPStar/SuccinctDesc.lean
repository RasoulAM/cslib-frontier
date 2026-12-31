/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Kleene
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Tactic.PolyTime

/-!
# Succinct bit-query descriptions for native multi-tape Turing machines

A *succinct bit-query description* (`Cslib.Complexity.MIPStar.IsSuccinctDesc deg c n x`) represents
a bit string `x : List Bool` of length at most `2 ^ n` implicitly through a native
`Turing.MultiTapeTM.Universal.Desc` `c` that answers every binary bit query `m : ℕ` with
`encSilentOption encBool x[m]?` within `(n + 1) * (m.size + 1) ^ deg` steps.

This adapts the succinct bit-query description interface (as formulated for cost-charged machines
in `vidick/MIPRE-formalization`) to `cslib-frontier`'s native `Turing.MultiTapeTM.Universal` model.
Because reading a binary query `m` charges `m.size` steps, the per-query budget includes the factor
`(m.size + 1) ^ deg` for a fixed universal degree `Cslib.Complexity.MIPStar.bitQueryDeg` derived
from `exists_unboundedSearch`.

## Main definitions

* `Cslib.Complexity.MIPStar.IsSuccinctDesc`: succinct bit-query description predicate at degree
  `deg` and scale parameter `n`.
* `Cslib.Complexity.MIPStar.bitQueryDeg`: universal query-length degree of the native bit-query
  compiler.
* `Cslib.Complexity.MIPStar.bitQueryDesc`: hardwires `(c, w)` into the universal bit-query
  controller to answer bit queries about the output of `c` on `w`.

## Main results

* `Cslib.Complexity.MIPStar.IsSuccinctDesc.mono`,
  `Cslib.Complexity.MIPStar.IsSuccinctDesc.unique`: monotonicity in `(n, deg)` and uniqueness of
  the described bit string.
* `Cslib.Complexity.MIPStar.one_le_bitQueryDeg`,
  `Cslib.Complexity.MIPStar.computableInPolyTime_bitQueryDesc`,
  `Cslib.Complexity.MIPStar.descLen_bitQueryDesc_le`,
  `Cslib.Complexity.MIPStar.bitQueryDesc_runWord_eq`,
  `Cslib.Complexity.MIPStar.isSuccinctDesc_bitQueryDesc`: positive query degree, polynomial-time
  compilation, quadratic description length, explicit clocked evaluation, and succinctness transfer
  for `bitQueryDesc`.

## References

* Succinct bit-query description interface and bit-query compiler design informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
* Direct `CslibFrontier` dependencies authored by Clément Trecourt (`Halting/UnboundedSearch`),
  Edward Lockhart (`Halting/UnboundedSearch`), and Karn Seth (`Complexity/PolyTime/Nat/Binary`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Cslib.Complexity.MIPStar

open Turing.MultiTapeTM

/-! ### Succinct bit-query description predicate -/

/-- `(c, n)` **succinctly describes** `x : List Bool` at query-length degree `deg`:
`x.length ≤ 2 ^ n` and for every binary index `m : ℕ`, `c` returns `encSilentOption encBool x[m]?`
within `(n + 1) * (m.size + 1) ^ deg` steps. -/
@[expose] def IsSuccinctDesc (deg : ℕ) (c : Universal.Desc) (n : ℕ) (x : List Bool) : Prop :=
  x.length ≤ 2 ^ n ∧
    ∀ m : ℕ,
      Universal.runWord c (encNat m) ((n + 1) * (m.size + 1) ^ deg) =
        some (encSilentOption encBool x[m]?)

namespace IsSuccinctDesc

/-- Succinctness is monotone in both the scale parameter `n` and the query-length degree `deg`. -/
theorem mono {deg deg' n n' : ℕ} {c : Universal.Desc} {x : List Bool}
    (hn : n ≤ n') (hd : deg ≤ deg') (h : IsSuccinctDesc deg c n x) :
    IsSuccinctDesc deg' c n' x := by
  refine ⟨h.1.trans (Nat.pow_le_pow_right (by omega) hn), fun m => ?_⟩
  refine Universal.runWord_mono ?_ (h.2 m)
  exact Nat.mul_le_mul (Nat.add_le_add_right hn 1) (Nat.pow_le_pow_right (Nat.succ_pos _) hd)

/-- A succinct description uniquely determines its bit string, independently of `(n, deg)`. -/
theorem unique {deg₁ deg₂ n₁ n₂ : ℕ} {c : Universal.Desc} {x y : List Bool}
    (hx : IsSuccinctDesc deg₁ c n₁ x) (hy : IsSuccinctDesc deg₂ c n₂ y) : x = y := by
  refine List.ext_getElem? fun m => ?_
  exact (encSilentOption encBool).injective (Universal.runWord_eq_of_eq_some (hx.2 m) (hy.2 m))

end IsSuccinctDesc

/-! ### Universal bit-query compiler -/

private abbrev encBitQueryInput : (Universal.Desc × List Bool) × ℕ ↪ List Bool :=
  encProd (encProd Universal.eDesc encBits) encNat

private structure BitQuerySpec where
  ctrl : Universal.Desc
  C : ℕ
  deg : ℕ
  deg_pos : 1 ≤ deg
  runs : ∀ (c : Universal.Desc) (w y : List Bool) (t m : ℕ),
    Universal.runWord c w t = some y →
    Universal.runWord ctrl (encBitQueryInput ((c, w), m))
      (C * (t + (encBitQueryInput ((c, w), m)).length + 1) ^ deg) =
      some (encSilentOption encBool y[m]?)

private theorem getElem?_min_length (y : List Bool) (m : ℕ) : y[min m y.length]? = y[m]? := by
  by_cases h : m < y.length
  · simp [Nat.min_eq_left h.le]
  · rw [Nat.min_eq_right (Nat.le_of_not_lt h), List.getElem?_eq_none le_rfl,
      List.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem bitQuerySpec_nonempty : Nonempty BitQuerySpec := by
  classical
  let step : ((Universal.Desc × List Bool) × ℕ) → ℕ → Option (Option Bool) := fun q s =>
    (Universal.runWord q.1.1 q.1.2 s).map fun y => y[min y.length q.2]?
  have hstep : ComputableInPolyTime (fun r : (((Universal.Desc × List Bool) × ℕ) × ℕ) =>
      step r.1 r.2) (encProd encBitQueryInput encUnary)
      (encSilentOption (encSilentOption encBool)) := by
    have hrun : ComputableInPolyTime (fun r : (((Universal.Desc × List Bool) × ℕ) × ℕ) =>
        Universal.runWord r.1.1.1 r.1.1.2 r.2) (encProd encBitQueryInput encUnary)
        (encSilentOption encBits) :=
      Universal.computableInPolyTime_runWord (by polytime) (by polytime) (by polytime)
    have hbody : ComputableInPolyTime
        (fun p : (((Universal.Desc × List Bool) × ℕ) × ℕ) × List Bool =>
          p.2[min p.2.length p.1.1.2]?)
        (encProd (encProd encBitQueryInput encUnary) encBits) (encSilentOption encBool) := by
      have hidx : ComputableInPolyTime
          (fun p : (((Universal.Desc × List Bool) × ℕ) × ℕ) × List Bool =>
            min p.2.length p.1.1.2)
          (encProd (encProd encBitQueryInput encUnary) encBits) encUnary :=
        ComputableInPolyTime.binary_min_unary' (by polytime) (by polytime)
      exact ComputableInPolyTime.bitsGetElem? (by polytime) hidx
    exact hrun.optionMapWithInput hbody
  obtain ⟨k, State, _, tm, C, D, hrun, -⟩ := exists_unboundedSearch hstep
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨⟨Universal.desc eS Universal.eBit tm, C, max 1 D, le_max_left 1 D, ?_⟩⟩
  intro c w y t m ho
  have hex : ∃ s, (step ((c, w), m) s).isSome := ⟨t, by simp [step, ho]⟩
  let t₀ := Nat.find hex
  have ht₀_le : t₀ ≤ t := Nat.find_min' hex (by simp [step, ho])
  obtain ⟨b₀, hb₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  change step ((c, w), m) t₀ = some b₀ at hb₀
  obtain ⟨y₀, hy₀, hb⟩ := Option.map_eq_some_iff.mp hb₀
  have hy_eq : y₀ = y := Universal.runWord_eq_of_eq_some hy₀ ho
  subst hy_eq
  have hb_eq : b₀ = y₀[m]? := by
    rw [← hb, Nat.min_comm, getElem?_min_length]
  subst hb_eq
  have htm := hrun ((c, w), m) t₀ y₀[m]? (fun s hs => by simpa using Nat.find_min hex hs) hb₀
  refine Universal.runWord_mono ?_ (Universal.runWord_desc_of_computesInTimeAndSpace eS htm)
  exact (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega) D)).trans
    (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right 1 D)))

private noncomputable def bitQuerySpec : BitQuerySpec := Classical.choice bitQuerySpec_nonempty

/-- Universal query-length degree of the native `MultiTapeTM` bit-query compiler. -/
noncomputable def bitQueryDeg : ℕ := bitQuerySpec.deg

/-- `bitQueryDeg` is at least `1`. -/
theorem one_le_bitQueryDeg : 1 ≤ bitQueryDeg := bitQuerySpec.deg_pos

/-- Compile a machine `c` and input `w` into a bit-query description that answers binary query `m`
with the `m`-th bit of `c`'s output on `w`. -/
noncomputable def bitQueryDesc (c : Universal.Desc) (w : List Bool) : Universal.Desc :=
  Universal.hardwire bitQuerySpec.ctrl (delimit (encProd Universal.eDesc encBits (c, w)))

/-- Compiling `(c, w)` into its bit-query description `bitQueryDesc c w` is polynomial time. -/
theorem computableInPolyTime_bitQueryDesc :
    ComputableInPolyTime (fun p : Universal.Desc × List Bool => bitQueryDesc p.1 p.2)
      (encProd Universal.eDesc encBits) Universal.eDesc := by
  have h1 : ComputableInPolyTime
      (fun p : Universal.Desc × List Bool => encProd Universal.eDesc encBits p)
      (encProd Universal.eDesc encBits) encBits :=
    ComputableInPolyTime.encoding_comp ComputableInPolyTime.id'
  exact Universal.computableInPolyTime_hardwire_comp
    (ComputableInPolyTime.const bitQuerySpec.ctrl) (by polytime)

/-- Quadratic upper bound on the encoded description length of `bitQueryDesc c w`. -/
theorem descLen_bitQueryDesc_le :
    ∃ C : ℕ, ∀ (c : Universal.Desc) (w : List Bool),
      Universal.descLen (bitQueryDesc c w) ≤ C * (Universal.descLen c + w.length + 1) ^ 2 := by
  let L := 2 * Universal.descLen bitQuerySpec.ctrl + 6
  refine ⟨2500 * L ^ 2, fun c w => ?_⟩
  have hlen : (encProd Universal.eDesc encBits
      (bitQuerySpec.ctrl, delimit (encProd Universal.eDesc encBits (c, w)))).length ≤
      L * (Universal.descLen c + w.length + 1) := by
    simp only [length_encProd, length_delimit, Universal.descLen, encBits_apply, L]
    nlinarith
  exact (Universal.Hardwire.descLen_hardwire_le bitQuerySpec.ctrl _).trans
    ((Nat.mul_le_mul_left 2500 (Nat.pow_le_pow_left hlen 2)).trans_eq
      (by rw [Nat.mul_pow, Nat.mul_assoc]))

/-- Factored polynomial step bound for `bitQueryDesc c w` answering binary bit query `m`. -/
theorem bitQueryDesc_runWord_eq :
    ∃ C : ℕ, ∀ (c : Universal.Desc) (w y : List Bool) (t m : ℕ),
      Universal.runWord c w t = some y →
      Universal.runWord (bitQueryDesc c w) (encNat m)
        (C * (t + Universal.descLen c + w.length + 1) ^ bitQueryDeg *
          (m.size + 1) ^ bitQueryDeg) =
        some (encSilentOption encBool y[m]?) := by
  let D := bitQuerySpec.deg
  have hD : 1 ≤ D := bitQuerySpec.deg_pos
  let Ctot := 12 + bitQuerySpec.C * 8 ^ D
  refine ⟨Ctot, fun c w y t m ho => ?_⟩
  have hctrl := bitQuerySpec.runs c w y t m ho
  have hhw := Universal.runWord_hardwire bitQuerySpec.ctrl
    (delimit (encProd Universal.eDesc encBits (c, w))) (encNat m)
    (bitQuerySpec.C * (t + (encBitQueryInput ((c, w), m)).length + 1) ^ D)
  have hcat : delimit (encProd Universal.eDesc encBits (c, w)) ++ encNat m =
      encBitQueryInput ((c, w), m) := rfl
  rw [hcat, hctrl] at hhw
  refine Universal.runWord_mono ?_ hhw
  set A := t + Universal.descLen c + w.length + 1
  set M := m.size + 1
  have hA : 1 ≤ A := Nat.succ_pos _
  have hM : 1 ≤ M := Nat.succ_pos _
  have hlenIn : (encBitQueryInput ((c, w), m)).length =
      2 * (2 * Universal.descLen c + 1 + w.length) + 1 + m.size := by
    simp [encBitQueryInput, Universal.descLen, encNat_apply, Nat.size_eq_bits_len]
  have hprep : 2 * ((delimit (encProd Universal.eDesc encBits (c, w))).length +
      (encNat m).length) + 4 ≤ 12 * A ^ D * M ^ D := by
    have hlin : 2 * ((delimit (encProd Universal.eDesc encBits (c, w))).length +
        (encNat m).length) + 4 ≤ 12 * (A * M) := by
      simp only [length_delimit, length_encProd, Universal.descLen, encBits_apply, encNat_apply,
        ← Nat.size_eq_bits_len, A, M]
      nlinarith
    calc _ ≤ 12 * (A * M) := hlin
      _ ≤ 12 * (A * M) ^ D := Nat.mul_le_mul_left 12 (Nat.le_self_pow (by omega) _)
      _ = 12 * A ^ D * M ^ D := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hsim : bitQuerySpec.C * (t + (encBitQueryInput ((c, w), m)).length + 1) ^ D ≤
      bitQuerySpec.C * 8 ^ D * A ^ D * M ^ D := by
    have hbase : t + (encBitQueryInput ((c, w), m)).length + 1 ≤ 8 * A * M := by
      rw [hlenIn]
      dsimp only [A, M]
      nlinarith
    calc _ ≤ bitQuerySpec.C * (8 * A * M) ^ D :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase D)
      _ = bitQuerySpec.C * 8 ^ D * A ^ D * M ^ D := by
          rw [Nat.mul_pow, Nat.mul_pow]
          ring
  change _ ≤ (12 + bitQuerySpec.C * 8 ^ D) * A ^ D * M ^ D
  nlinarith

/-- Whenever `c` computes `y` on `w` within `t` steps and the bit-query overhead fits inside
`n + 1`, `bitQueryDesc c w` is a succinct description of `y` at scale `n`. -/
theorem isSuccinctDesc_bitQueryDesc :
    ∃ C : ℕ, ∀ (c : Universal.Desc) (w y : List Bool) (t n : ℕ),
      Universal.runWord c w t = some y →
      y.length ≤ 2 ^ n →
      C * (t + Universal.descLen c + w.length + 1) ^ bitQueryDeg ≤ n + 1 →
      IsSuccinctDesc bitQueryDeg (bitQueryDesc c w) n y := by
  obtain ⟨C, hC⟩ := bitQueryDesc_runWord_eq
  refine ⟨C, fun c w y t n ho hlen hbd => ⟨hlen, fun m => ?_⟩⟩
  exact Universal.runWord_mono (Nat.mul_le_mul_right _ hbd) (hC c w y t m ho)

/-! ### Non-vacuity and boundary witnesses -/

-- Empty-word, 1-bit, and multi-bit `IsSuccinctDesc` witnesses via `bitQueryDesc`.
private example :
    ∃ (c : Universal.Desc) (n : ℕ), IsSuccinctDesc bitQueryDeg c n [] := by
  obtain ⟨d, Cd, Kd, hd⟩ := Universal.exists_desc_of_polyTime (enc := encBits)
    (ComputableInPolyTime.const [])
  obtain ⟨Cbq, hbq⟩ := isSuccinctDesc_bitQueryDesc
  let n := Cbq * (Cd * 1 ^ Kd + Universal.descLen d + 0 + 1) ^ bitQueryDeg
  exact ⟨bitQueryDesc d [], n,
    hbq d [] [] (Cd * 1 ^ Kd) n (hd []) (Nat.zero_le _) (Nat.le_succ _)⟩

private example :
    ∃ (c : Universal.Desc) (n : ℕ), IsSuccinctDesc bitQueryDeg c n [true] := by
  obtain ⟨d, Cd, Kd, hd⟩ := Universal.exists_desc_of_polyTime (enc := encBits)
    (ComputableInPolyTime.const [true])
  obtain ⟨Cbq, hbq⟩ := isSuccinctDesc_bitQueryDesc
  let n := Cbq * (Cd * 1 ^ Kd + Universal.descLen d + 0 + 1) ^ bitQueryDeg
  exact ⟨bitQueryDesc d [], n,
    hbq d [] [true] (Cd * 1 ^ Kd) n (hd []) (Nat.one_le_pow n 2 (by omega)) (Nat.le_succ _)⟩

private example :
    ∃ (c : Universal.Desc) (n : ℕ), IsSuccinctDesc bitQueryDeg c n [true, false, true] := by
  obtain ⟨d, Cd, Kd, hd⟩ := Universal.exists_desc_of_polyTime (enc := encBits)
    (ComputableInPolyTime.const [true, false, true])
  obtain ⟨Cbq, hbq⟩ := isSuccinctDesc_bitQueryDesc
  let n := max 2 (Cbq * (Cd * 1 ^ Kd + Universal.descLen d + 0 + 1) ^ bitQueryDeg)
  exact ⟨bitQueryDesc d [], n,
    hbq d [] [true, false, true] (Cd * 1 ^ Kd) n (hd [])
      (le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      (le_trans (le_max_right _ _) (Nat.le_succ _))⟩

end Cslib.Complexity.MIPStar
