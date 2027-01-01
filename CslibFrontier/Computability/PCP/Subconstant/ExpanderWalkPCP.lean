/-
Copyright (c) 2027 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PCP.Approximation.MaxCSP
public import CslibFrontier.Foundations.Combinatorics.Expander.GabberGalil
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.GetD

/-!
# Expander-walk subconstant-soundness base PCP

Pads a binary constraint graph's edge list with dummy accepting edges to `s ^ 2` (`gridSide`),
places them on the `8`-regular Gabber–Galil expander `Cslib.RotationMap.gabberGalil s` (spectral
expansion `≤ 23 / 24`), and emits one `(t + 1)`-edge `WalkTest` per length-`t` walk.

Each test verifies its `t + 1` edges locally against `2 * (t + 1)` queried answers in uniform
polynomial time (`WalkTest.isPolyTime_checkLocal`). Completeness is preserved
(`satisfiable_expanderWalkCSP_iff`), and the expander-walk hitting property
(`Cslib.RotationMap.dens_filter_forall_walkAt_mem_le_pow`) drives soundness on gap-`δ` graphs down
to `(1 - δ / 96) ^ (t + 1)` (`val_expanderWalkCSP_le`). Whenever `t ≤ c * log₂ (|E| + 1) + d`,
`expanderWalkCSP` is uniformly `ComputableInPolyTime`, yielding `exists_GapWalkCSP_npHard` and the
subconstant-soundness SAT reduction `subconstantWalkCSP_of_gapGraph`.

## References

* [Gabber–Galil][GabberGalil1981]; [Kahale][Kahale1995]; [Dinur][Dinur2007];
  [Arora–Barak][AroraBarak09]; [Vadhan][Vadhan2012], Theorem 4.17.
* D. Moshkovitz and R. Raz, *Two-query PCP with subconstant error*, J. ACM 57(5), 2010
  (ECCC TR08-071, 2008).

## Attribution

Reuses read-only modules from `CslibFrontier` authored by Bolton Bailey and Samuel Schlesinger
(`CslibFrontier/Computability/PCP/Encoded/Basic.lean`,
`CslibFrontier/Computability/PCP/Encoded/GapTheorem.lean`), Edward Lockhart and Samuel Schlesinger
(`CslibFrontier/Foundations/Combinatorics/Expander/GabberGalil.lean`), Christian Reitwiessner
and Samuel Schlesinger (`CslibFrontier/Tactic/EncLen.lean`), Christian Reitwiessner
(`CslibFrontier/Foundations/Algebra/Shear.lean`), Anton Kovsharov and Samuel Schlesinger
(`CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/Nat/Max.lean`), and
Samuel Schlesinger (`CslibFrontier/Computability/PCP/Approximation/MaxCSP.lean`,
`CslibFrontier/Foundations/Combinatorics/Expander/Hitting.lean`, and
`CslibFrontier/Computability/Machines/Turing/MultiTape/`).
-/

public section

namespace Cslib.PCP.Subconstant

open Cslib.PCP Cslib.PCP.Encoded Cslib.RotationMap Finset Turing.MultiTapeTM
open scoped BigOperators

/-! ### Square-grid padding parameter -/

/-- Least positive integer `s` with `m ≤ s ^ 2` (`1` if `m ≤ 1`, else `⌊√(m - 1)⌋ + 1`). -/
def gridSide (m : ℕ) : ℕ :=
  if m ≤ 1 then 1 else (m - 1).sqrt + 1

/-- Defining equation for `gridSide`. -/
@[scoped grind =]
theorem gridSide_def (m : ℕ) : gridSide m = if m ≤ 1 then 1 else (m - 1).sqrt + 1 := by rfl

/-- `gridSide 0 = 1`. -/
@[simp, scoped grind =]
theorem gridSide_zero : gridSide 0 = 1 := by rfl

/-- `gridSide 1 = 1`. -/
@[simp, scoped grind =]
theorem gridSide_one : gridSide 1 = 1 := by rfl

/-- `gridSide m` is always at least `1`. -/
theorem one_le_gridSide (m : ℕ) : 1 ≤ gridSide m := by
  unfold gridSide; split_ifs <;> omega

scoped grind_pattern one_le_gridSide => gridSide m

/-- `gridSide m` is always nonzero. -/
instance instNeZeroGridSide (m : ℕ) : NeZero (gridSide m) :=
  ⟨Nat.pos_iff_ne_zero.mp (one_le_gridSide m)⟩

/-- Every `m` fits in `gridSide m ^ 2`. -/
theorem le_gridSide_sq (m : ℕ) : m ≤ gridSide m ^ 2 := by
  unfold gridSide
  split_ifs with hm
  · interval_cases m <;> decide
  · have hlt := Nat.lt_succ_sqrt' (m - 1); rw [Nat.succ_eq_add_one] at hlt; omega

scoped grind_pattern le_gridSide_sq => gridSide m

/-- For `m ≥ 1`, square-grid padding increases the edge count by at most a factor of `4`. -/
theorem gridSide_sq_le_four_mul {m : ℕ} (hm : 1 ≤ m) : gridSide m ^ 2 ≤ 4 * m := by
  unfold gridSide; split_ifs with h1
  · omega
  · have hs : 1 ≤ (m - 1).sqrt := Nat.le_sqrt.mpr (by omega)
    have hsq := Nat.sqrt_le' (m - 1); have hm1 : m - 1 + 1 = m := by omega
    nlinarith

/-- Computing `gridSide` in unary is polynomial-time via bounded search for `(m - 1).sqrt`. -/
@[fun_prop]
theorem isPolyTime_gridSide : ComputableInPolyTime gridSide encUnary encUnary := by
  have heq (m : ℕ) : gridSide m =
      if decide (m ≤ 1) then 1 else Nat.findGreatest (fun s => s * s ≤ m - 1) m + 1 := by
    rw [gridSide_def]; simp only [decide_eq_true_eq]; split_ifs with h1
    · rfl
    · exact congrArg (· + 1) <| le_antisymm
        (Nat.le_findGreatest ((Nat.sqrt_le_self _).trans (by omega)) (Nat.sqrt_le _))
        (Nat.le_sqrt.mpr (Nat.findGreatest_spec (P := fun s => s * s ≤ m - 1) (Nat.zero_le m)
          (by simp)))
  have hsearch : ComputableInPolyTime
      (fun m : ℕ => Nat.findGreatest (fun s => s * s ≤ m - 1) m) encUnary encUnary :=
    ComputableInPolyTime.findGreatest (by polytime) (by polytime)
  have hcond : ComputableInPolyTime
      (fun m : ℕ => if decide (m ≤ 1) then 1 else
        Nat.findGreatest (fun s => s * s ≤ m - 1) m + 1) encUnary encUnary :=
    (ComputableInPolyTime.unary_le' (by polytime) (by polytime)).ite' (by polytime)
      (ComputableInPolyTime.unary_add' hsearch (by polytime))
  exact hcond.of_enc_eq fun m => congrArg encUnary (heq m)

/-! ### Executable Gabber–Galil steps and walks on `ℕ × ℕ` -/

/-- Encoding of a single `gabberGalil` dart label `Fin 4 × Bool`. -/
abbrev encWalkStep : (Fin 4 × Bool) ↪ List Bool := encProd (encFinEnum (Fin 4)) encBool

/-- Encoding of a list of `gabberGalil` walk step labels. -/
abbrev encWalkSteps : List (Fin 4 × Bool) ↪ List Bool := encList encWalkStep

/-- One executable step of `gabberGalil s` on coordinate pairs `(x, y) ∈ [0, s) × [0, s)`. -/
@[expose] def gabberGalilStepNat (s : ℕ) (v : ℕ × ℕ) (d : Fin 4 × Bool) : ℕ × ℕ :=
  if s = 0 then (0, 0)
  else match d with
    | (⟨0, _⟩, false) => ((v.1 + v.2) % s, v.2 % s)
    | (⟨0, _⟩, true) => ((v.1 + (s - v.2 % s)) % s, v.2 % s)
    | (⟨1, _⟩, false) => ((v.1 + v.2 + 1) % s, v.2 % s)
    | (⟨1, _⟩, true) => ((v.1 + (s - v.2 % s) + (s - 1)) % s, v.2 % s)
    | (⟨2, _⟩, false) => (v.1 % s, (v.2 + v.1) % s)
    | (⟨2, _⟩, true) => (v.1 % s, (v.2 + (s - v.1 % s)) % s)
    | (⟨3, _⟩, false) => (v.1 % s, (v.2 + v.1 + 1) % s)
    | (⟨3, _⟩, true) => (v.1 % s, (v.2 + (s - v.1 % s) + (s - 1)) % s)

/-- Every coordinate produced by `gabberGalilStepNat s` lies below `s` whenever `0 < s`. -/
theorem gabberGalilStepNat_lt {s : ℕ} (hs : 0 < s) (v : ℕ × ℕ) (d : Fin 4 × Bool) :
    (gabberGalilStepNat s v d).1 < s ∧ (gabberGalilStepNat s v d).2 < s := by
  rcases d with ⟨k, b⟩
  fin_cases k <;> cases b <;>
    simp only [gabberGalilStepNat, hs.ne', ↓reduceIte] <;> exact ⟨Nat.mod_lt _ hs, Nat.mod_lt _ hs⟩

scoped grind_pattern gabberGalilStepNat_lt => gabberGalilStepNat s v d

/-- Every coordinate produced by `gabberGalilStepNat s` is at most `s`, even when `s = 0`. -/
theorem gabberGalilStepNat_le (s : ℕ) (v : ℕ × ℕ) (d : Fin 4 × Bool) :
    (gabberGalilStepNat s v d).1 ≤ s ∧ (gabberGalilStepNat s v d).2 ≤ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [gabberGalilStepNat]
  · exact ⟨(gabberGalilStepNat_lt hs v d).1.le, (gabberGalilStepNat_lt hs v d).2.le⟩

/-- On torus coordinates `(x.val, y.val)`, `gabberGalilStepNat s` agrees verbatim with
`(gabberGalil s).neighbor`. -/
theorem gabberGalilStepNat_eq_neighbor {s : ℕ} [NeZero s]
    (v : ZMod s × ZMod s) (d : Fin 4 × Bool) :
    gabberGalilStepNat s (v.1.val, v.2.val) d =
      (((gabberGalil s).neighbor v d).1.val, ((gabberGalil s).neighbor v d).2.val) := by
  have hs : 0 < s := NeZero.pos s
  have hsub (a : ℕ) : ((s - a % s : ℕ) : ZMod s) = -(a : ZMod s) := by
    rw [Nat.cast_sub (Nat.mod_lt a hs).le, ZMod.natCast_self, zero_sub, ZMod.natCast_mod]
  have heq {a b : ℕ} (ha : a < s) (hb : b < s) (h : (a : ZMod s) = (b : ZMod s)) : a = b := by
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this
  have hlt := gabberGalilStepNat_lt hs (v.1.val, v.2.val) d
  have hcast : (((gabberGalilStepNat s (v.1.val, v.2.val) d).1 : ZMod s),
      ((gabberGalilStepNat s (v.1.val, v.2.val) d).2 : ZMod s)) =
      (gabberGalil s).neighbor v d := by
    rcases d with ⟨k, b⟩
    fin_cases k <;> cases b <;>
      ext <;>
      simp [gabberGalilStepNat, NeZero.ne s, gabberGalil, gabberGalilMove,
        neighbor_ofPerms_false, neighbor_ofPerms_true,
        shearFst_apply, shearSnd_apply, shearFst_symm, shearSnd_symm,
        ZMod.natCast_mod, hsub, Nat.cast_sub (Nat.succ_le_of_lt hs)] <;>
      ring
  exact Prod.ext
    (heq hlt.1 (ZMod.val_lt _) ((congrArg Prod.fst hcast).trans (ZMod.natCast_zmod_val _).symm))
    (heq hlt.2 (ZMod.val_lt _) ((congrArg Prod.snd hcast).trans (ZMod.natCast_zmod_val _).symm))

/-- One step of `gabberGalilStepNat` is polynomial-time in unary modulus, coordinates, and step. -/
@[fun_prop]
theorem isPolyTime_gabberGalilStepNat :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) × (Fin 4 × Bool) =>
        gabberGalilStepNat p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encProd encUnary encUnary) encWalkStep))
      (encProd encUnary encUnary) := by
  let encIn := encProd encUnary (encProd (encProd encUnary encUnary) encWalkStep)
  have hbranch (d : Fin 4 × Bool) : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) × (Fin 4 × Bool) => gabberGalilStepNat p.1 p.2.1 d)
      encIn (encProd encUnary encUnary) := by
    rcases d with ⟨k, b⟩; fin_cases k <;> cases b <;> dsimp only [gabberGalilStepNat] <;> polytime
  exact (by polytime : ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) × (Fin 4 × Bool) => p.2.2)
    encIn encWalkStep).finite_cases hbranch

private def walkFoldStep (s : ℕ) (st : (ℕ × ℕ) × List (ℕ × ℕ)) (d : Fin 4 × Bool) :
    (ℕ × ℕ) × List (ℕ × ℕ) :=
  let next := gabberGalilStepNat s st.1 d
  (next, next :: st.2)

/-- Executable trajectory of a length-`ds.length` walk in `gabberGalil s` starting at `v`. -/
def gabberGalilWalkNat (s : ℕ) (v : ℕ × ℕ) (ds : List (Fin 4 × Bool)) : List (ℕ × ℕ) :=
  (ds.foldl (walkFoldStep s) (v, [v])).2.reverse

private theorem foldl_walkFoldStep_eq (s : ℕ) (v : ℕ × ℕ) (acc : List (ℕ × ℕ))
    (ds : List (Fin 4 × Bool)) :
    (ds.foldl (walkFoldStep s) (v, acc)).2.reverse =
      acc.reverse ++ (ds.foldl (walkFoldStep s) (v, [])).2.reverse := by
  induction ds generalizing v acc with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldl_cons, walkFoldStep]
    rw [ih _ (_ :: acc), ih _ [_], List.reverse_cons, List.reverse_singleton, List.append_assoc]

/-- `gabberGalilWalkNat` on an empty step list returns `[v]`. -/
@[simp, scoped grind =]
theorem gabberGalilWalkNat_nil (s : ℕ) (v : ℕ × ℕ) : gabberGalilWalkNat s v [] = [v] := by rfl

/-- `gabberGalilWalkNat` on a nonempty step list prepends `v` to the remaining walk. -/
@[simp, scoped grind =]
theorem gabberGalilWalkNat_cons (s : ℕ) (v : ℕ × ℕ) (d : Fin 4 × Bool)
    (ds : List (Fin 4 × Bool)) :
    gabberGalilWalkNat s v (d :: ds) =
      v :: gabberGalilWalkNat s (gabberGalilStepNat s v d) ds := by
  unfold gabberGalilWalkNat
  rw [List.foldl_cons, walkFoldStep, foldl_walkFoldStep_eq s _ [_, v],
    foldl_walkFoldStep_eq s _ [_]]
  simp

/-- The walk visits `ds.length + 1` vertices. -/
@[simp, scoped grind =]
theorem length_gabberGalilWalkNat (s : ℕ) (v : ℕ × ℕ) (ds : List (Fin 4 × Bool)) :
    (gabberGalilWalkNat s v ds).length = ds.length + 1 := by
  induction ds generalizing v with
  | nil => simp
  | cons d ds ih => simp [ih]

/-- **Exact trajectory correspondence**: the `i`-th vertex of `gabberGalilWalkNat s` equals the
`(ZMod.val, ZMod.val)` coordinates of `(gabberGalil s).walkAt` at step `i`. -/
theorem getElem_gabberGalilWalkNat {s : ℕ} [NeZero s] (v : ZMod s × ZMod s)
    (ds : List (Fin 4 × Bool))
    {i : ℕ} (hi : i < (gabberGalilWalkNat s (v.1.val, v.2.val) ds).length) :
    (gabberGalilWalkNat s (v.1.val, v.2.val) ds)[i] =
      (((gabberGalil s).walkAt (v, fun j : Fin ds.length => ds[j]) i).1.val,
       ((gabberGalil s).walkAt (v, fun j : Fin ds.length => ds[j]) i).2.val) := by
  induction ds generalizing v i with
  | nil =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0; simp
  | cons d ds ih =>
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < (gabberGalilWalkNat s ((gabberGalil s).neighbor v d |>.1.val,
          (gabberGalil s).neighbor v d |>.2.val) ds).length := by
        simpa [length_gabberGalilWalkNat] using hi
      have hcons : (fun k : Fin (d :: ds).length => (d :: ds)[k]) =
          Fin.cons d (fun k : Fin ds.length => ds[k]) := funext (Fin.cases rfl fun _ => rfl)
      simp only [gabberGalilWalkNat_cons, List.getElem_cons_succ, gabberGalilStepNat_eq_neighbor]
      rw [ih _ hj, hcons, walkAt_cons_succ]

/-- Computing the full trajectory `gabberGalilWalkNat` is uniformly polynomial-time. -/
@[fun_prop]
theorem isPolyTime_gabberGalilWalkNat :
    ComputableInPolyTime (fun p : ℕ × (ℕ × ℕ) × List (Fin 4 × Bool) =>
        gabberGalilWalkNat p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd (encProd encUnary encUnary) encWalkSteps))
      (encList (encProd encUnary encUnary)) := by
  let encV := encProd encUnary encUnary
  let encIn := encProd encUnary (encProd encV encWalkSteps)
  let encSt := encProd encV (encList encV)
  let encStep := encProd (encProd encUnary encSt) encWalkStep
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × ((ℕ × ℕ) × List (ℕ × ℕ))) × (Fin 4 × Bool) =>
        walkFoldStep q.1.1 q.1.2 q.2) encStep encSt := by
    have hnext : ComputableInPolyTime
        (fun q : (ℕ × ((ℕ × ℕ) × List (ℕ × ℕ))) × (Fin 4 × Bool) =>
          gabberGalilStepNat q.1.1 q.1.2.1 q.2) encStep encV :=
      isPolyTime_gabberGalilStepNat.comp (by polytime : ComputableInPolyTime
        (fun q : (ℕ × ((ℕ × ℕ) × List (ℕ × ℕ))) × (Fin 4 × Bool) => (q.1.1, q.1.2.1, q.2))
        encStep (encProd encUnary (encProd encV encWalkStep)))
    unfold walkFoldStep; exact hnext.prod (hnext.cons' (by polytime))
  let B (p : ℕ × (ℕ × ℕ) × List (Fin 4 × Bool)) : ℕ := max p.1 (max p.2.1.1 p.2.1.2)
  have hB : ComputableInPolyTime B encIn encUnary := by unfold B; polytime
  have hlenV {v : ℕ × ℕ} {b : ℕ} (h1 : v.1 ≤ b) (h2 : v.2 ≤ b) : (encV v).length ≤ 3 * b + 1 := by
    enc_len [encV]
  have hfold : ComputableInPolyTime
      (fun p : ℕ × (ℕ × ℕ) × List (Fin 4 × Bool) =>
        p.2.2.foldl (walkFoldStep p.1) (p.2.1, [p.2.1])) encIn encSt :=
    (ComputableInPolyTime.foldlWith_spec (par := Prod.fst) (list := fun p => p.2.2)
      (init := fun p => (p.2.1, [p.2.1])) (step := walkFoldStep)
      (by polytime) (by polytime) (by polytime) hstep
      (fun p pre st => st.1.1 ≤ B p ∧ st.1.2 ≤ B p ∧ st.2.length = pre.length + 1 ∧
        ∀ w ∈ st.2, w.1 ≤ B p ∧ w.2 ≤ B p)
      (fun p =>
        let h0 : p.2.1.1 ≤ B p ∧ p.2.1.2 ≤ B p :=
          ⟨le_trans (le_max_left _ _) (le_max_right _ _),
            le_trans (le_max_right _ _) (le_max_right _ _)⟩
        ⟨h0.1, h0.2, rfl, fun w hw => (List.mem_singleton.mp hw) ▸ h0⟩)
      (fun p _ st d _ h => by
        have hlt := gabberGalilStepNat_le p.1 st.1 d
        have hb : (gabberGalilStepNat p.1 st.1 d).1 ≤ B p ∧
            (gabberGalilStepNat p.1 st.1 d).2 ≤ B p :=
          ⟨hlt.1.trans (le_max_left _ _), hlt.2.trans (le_max_left _ _)⟩
        exact ⟨hb.1, hb.2, by simp [walkFoldStep, h.2.2.1], fun w hw =>
          (List.mem_cons.mp hw).elim (· ▸ hb) (h.2.2.2 w)⟩)
      (ComputableInPolyTime.polyBounded (by polytime) : PolyBounded (fun p => (encIn p).length)
        (fun p => (2 * (3 * B p + 1) + 1) + (p.2.2.length + 1) * (2 * (3 * B p + 1) + 1)))
      (fun p pre st hpre h => by
        have hv := hlenV h.1 h.2.1; have hplen := hpre.length_le
        have hl := length_encList_le_mul encV (by omega : st.2.length ≤ p.2.2.length + 1)
          fun w hw => hlenV (h.2.2.2 w hw).1 (h.2.2.2 w hw).2
        enc_len [encSt])).1
  exact ComputableInPolyTime.listReverseWithInput hfold.snd'

/-! ### Enumeration of length-`t` walk step lists -/

/-- The fixed list of all `8` step labels of `gabberGalil`. -/
@[expose] def allGabberGalilSteps : List (Fin 4 × Bool) :=
  (List.finRange 4).flatMap fun k => [(k, false), (k, true)]

/-- `allGabberGalilSteps` has length `8`. -/
@[simp, scoped grind =]
theorem length_allGabberGalilSteps : allGabberGalilSteps.length = 8 := by decide

/-- Every `Fin 4 × Bool` appears in `allGabberGalilSteps`. -/
@[simp]
theorem mem_allGabberGalilSteps (d : Fin 4 × Bool) : d ∈ allGabberGalilSteps := by
  fin_cases d <;> decide

/-- `allGabberGalilSteps` has no duplicates. -/
theorem nodup_allGabberGalilSteps : allGabberGalilSteps.Nodup := by decide

private def extendStepLists (acc : List (List (Fin 4 × Bool))) : List (List (Fin 4 × Bool)) :=
  allGabberGalilSteps.flatMap fun d => acc.map (d :: ·)

/-- All `8 ^ steps` length-`steps` walk step sequences in `Fin 4 × Bool`. -/
def walkStepLists (steps : ℕ) : List (List (Fin 4 × Bool)) :=
  extendStepLists^[steps] [[]]

/-- `walkStepLists 0 = [[]]`. -/
@[simp, scoped grind =]
theorem walkStepLists_zero : walkStepLists 0 = [[]] := by rfl

/-- `walkStepLists (steps + 1)` prepends each of the `8` steps to every length-`steps` sequence. -/
theorem walkStepLists_succ (steps : ℕ) :
    walkStepLists (steps + 1) =
      allGabberGalilSteps.flatMap fun d => (walkStepLists steps).map (d :: ·) := by
  unfold walkStepLists; rw [Function.iterate_succ_apply']; rfl

/-- There are exactly `8 ^ steps` walk step sequences of length `steps`. -/
@[simp, scoped grind =]
theorem length_walkStepLists (steps : ℕ) : (walkStepLists steps).length = 8 ^ steps := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [walkStepLists_succ,
      List.length_flatMap_of_forall_length_eq (k := (walkStepLists steps).length)
        (fun _ _ => List.length_map _), length_allGabberGalilSteps, ih, pow_succ']

/-- `walkStepLists steps` contains exactly the lists of length `steps`. -/
@[simp]
theorem mem_walkStepLists_iff {steps : ℕ} {ds : List (Fin 4 × Bool)} :
    ds ∈ walkStepLists steps ↔ ds.length = steps := by
  induction steps generalizing ds with
  | zero => simp
  | succ steps ih =>
    rw [walkStepLists_succ, List.mem_flatMap]
    constructor
    · rintro ⟨d, _, h⟩; obtain ⟨tl, htl, rfl⟩ := List.mem_map.mp h; simp [ih.mp htl]
    · intro hlen
      cases ds with
      | nil => simp at hlen
      | cons d tl =>
        exact ⟨d, mem_allGabberGalilSteps d,
          List.mem_map.mpr ⟨tl, ih.mpr (by simpa using hlen), rfl⟩⟩

/-- `walkStepLists steps` has no duplicate sequences. -/
theorem nodup_walkStepLists (steps : ℕ) : (walkStepLists steps).Nodup := by
  induction steps with
  | zero => simp
  | succ steps ih =>
    rw [walkStepLists_succ, List.nodup_flatMap]
    refine ⟨fun d _ => ih.map List.cons_injective,
      nodup_allGabberGalilSteps.imp fun hne xs hxs hys => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hxs
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hys
    exact hne (List.cons.inj heq).1.symm

/-- Enumerating `walkStepLists (steps x)` is uniformly polynomial-time whenever
`steps x ≤ c * Nat.log 2 (size x + 1) + d`. -/
theorem isPolyTime_walkStepLists_of_le_log {Input : Type} {input : Input ↪ List Bool}
    {steps size : Input → ℕ} (c d : ℕ)
    (hsteps : ComputableInPolyTime steps input encUnary)
    (hsize : ComputableInPolyTime size input encUnary)
    (hle : ∀ x, steps x ≤ c * Nat.log 2 (size x + 1) + d) :
    ComputableInPolyTime (fun x => walkStepLists (steps x)) input (encList encWalkSteps) := by
  have hext : ComputableInPolyTime extendStepLists
      (encList encWalkSteps) (encList encWalkSteps) := by
    unfold extendStepLists
    exact ComputableInPolyTime.flatMapWithInput (by polytime)
      (ComputableInPolyTime.mapWithInput (by polytime)
        (ComputableInPolyTime.cons' (by polytime) (by polytime)))
  let cap (x : Input) : ℕ := 8 ^ d * (size x + 1) ^ (3 * c)
  have hcap_pt : ComputableInPolyTime cap input encUnary := by
    have hpow : ComputableInPolyTime (fun x => (size x + 1) ^ (3 * c)) input encUnary := by
      induction (3 * c) with
      | zero => exact .const 1
      | succ k ih =>
        simpa only [pow_succ] using ComputableInPolyTime.unary_mul' ih
          (ComputableInPolyTime.unary_add' hsize (.const 1))
    exact ComputableInPolyTime.unary_mul' (.const (8 ^ d)) hpow
  have hpow_le (x : Input) : 8 ^ steps x ≤ cap x := by
    have h2 : 8 ^ (c * Nat.log 2 (size x + 1)) = (2 ^ Nat.log 2 (size x + 1)) ^ (3 * c) := by
      rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_mul, ← pow_mul]; congr 1; ring
    calc 8 ^ steps x ≤ 8 ^ (c * Nat.log 2 (size x + 1)) * 8 ^ d := by
          simpa only [pow_add] using Nat.pow_le_pow_right (by decide : 0 < 8) (hle x)
      _ = 8 ^ d * (2 ^ Nat.log 2 (size x + 1)) ^ (3 * c) := by rw [h2, mul_comm]
      _ ≤ cap x := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _)
  have hstep_len (a : Fin 4 × Bool) : (encWalkStep a).length ≤ 8 := by
    have h1 := length_encFinEnum_lt a.1
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    enc_len [encWalkStep]
  exact (ComputableInPolyTime.iterate_spec (count := steps) (init := fun _ => [[]])
    hsteps (.const [[]]) hext
    (fun _ i acc => acc.length = 8 ^ i ∧ ∀ ds ∈ acc, ds.length = i)
    (fun _ => ⟨rfl, fun ds hds => by simp [List.mem_singleton.mp hds]⟩)
    (fun _ i acc _ h => ⟨by
        unfold extendStepLists
        rw [List.length_flatMap_of_forall_length_eq (k := acc.length)
            (fun _ _ => List.length_map _), length_allGabberGalilSteps, h.1, pow_succ'],
      fun ds hds => by
        obtain ⟨_, _, hmem⟩ := List.mem_flatMap.mp hds
        obtain ⟨tl, htl, rfl⟩ := List.mem_map.mp hmem; simp [h.2 tl htl]⟩)
    (ComputableInPolyTime.polyBounded (by polytime) : PolyBounded (fun x => (input x).length)
      (fun x => cap x * (2 * (steps x * 17) + 1)))
    (fun x i acc hi h =>
      length_encList_le_mul encWalkSteps
        (h.1.le.trans ((Nat.pow_le_pow_right (by decide) hi).trans (hpow_le x))) fun ds hds =>
        length_encList_le_mul encWalkStep ((h.2 ds hds).le.trans hi) fun a _ => hstep_len a)).1

/-! ### Walk-test CSP structures, local verifier, and acceptance value -/

/-- A multi-edge verifier test checking all stored binary constraints simultaneously. -/
@[ext]
structure WalkTest (C : Type) where
  /-- Ordered list of binary-constraint edges checked simultaneously by this test. -/
  edges : List (Edge C)
  deriving DecidableEq, Repr

namespace WalkTest

variable {C α : Type}

/-- Encode a walk test as its framed list of encoded edges. -/
enc_structure encoding (enc : C ↪ List Bool) : WalkTest C where
  edges : (encList (Edge.encoding enc))

attribute [fun_prop] encoding_edges_polyTime encoding_mk_polyTime

/-- The ordered list of `2 * t.edges.length` vertex endpoints queried by `t`. -/
def queriedVertices (t : WalkTest C) : List ℕ :=
  t.edges.flatMap fun e => [e.src, e.dst]

/-- Defining equation for `WalkTest.queriedVertices`. -/
@[scoped grind =]
theorem queriedVertices_def (t : WalkTest C) :
    t.queriedVertices = t.edges.flatMap fun e => [e.src, e.dst] := by rfl

/-- A walk test on `q` edges queries `2 * q` vertex positions. -/
@[simp, scoped grind =]
theorem length_queriedVertices (t : WalkTest C) :
    t.queriedVertices.length = 2 * t.edges.length := by
  rw [queriedVertices, List.length_flatMap_of_forall_length_eq (k := 2) (fun _ _ => rfl),
    Nat.mul_comm]

/-- A vertex labelling `σ` satisfies `t` when it satisfies every edge of `t`. -/
def Satisfies (eval : C → α → α → Bool) (t : WalkTest C) (σ : ℕ → α) : Prop :=
  ∀ e ∈ t.edges, eval e.constraint (σ e.src) (σ e.dst) = true

/-- Defining equation for `WalkTest.Satisfies`. -/
@[scoped grind =]
theorem satisfies_iff (eval : C → α → α → Bool) (t : WalkTest C) (σ : ℕ → α) :
    t.Satisfies eval σ ↔ ∀ e ∈ t.edges, eval e.constraint (σ e.src) (σ e.dst) = true := by rfl

/-- Executable test satisfaction against a global labelling function. -/
def checkFn (eval : C → α → α → Bool) (t : WalkTest C) (σ : ℕ → α) : Bool :=
  t.edges.all fun e => eval e.constraint (σ e.src) (σ e.dst)

/-- `checkFn` decides `WalkTest.Satisfies`. -/
@[simp, scoped grind =]
theorem checkFn_eq_true_iff (eval : C → α → α → Bool) (t : WalkTest C) (σ : ℕ → α) :
    t.checkFn eval σ = true ↔ t.Satisfies eval σ := by simp [checkFn, Satisfies]

/-- Local verifier checking the `q` edges of `t` directly against `2 * q` supplied answers. -/
def checkLocal (eval : C → α → α → Bool) (fallback : α) (t : WalkTest C) (answers : List α) :
    Bool :=
  t.edges.zipIdx.all fun p =>
    eval p.1.constraint (answers.getD (2 * p.2) fallback) (answers.getD (2 * p.2 + 1) fallback)

/-- Defining equation for `WalkTest.checkLocal`. -/
@[scoped grind =]
theorem checkLocal_def (eval : C → α → α → Bool) (fallback : α) (t : WalkTest C)
    (answers : List α) :
    t.checkLocal eval fallback answers = t.edges.zipIdx.all fun p =>
      eval p.1.constraint (answers.getD (2 * p.2) fallback)
        (answers.getD (2 * p.2 + 1) fallback) := by rfl

/-- On `t.queriedVertices.map σ`, the local verifier accepts iff `σ` satisfies every edge of `t`. -/
@[simp, scoped grind =]
theorem checkLocal_map_queriedVertices (eval : C → α → α → Bool) (fallback : α) (t : WalkTest C)
    (σ : ℕ → α) :
    t.checkLocal eval fallback (t.queriedVertices.map σ) = true ↔ t.Satisfies eval σ := by
  have hget : ∀ (es : List (Edge C)) (i : ℕ) (hi : i < es.length),
      ((es.flatMap fun e => [e.src, e.dst]).map σ).getD (2 * i) fallback = σ es[i].src ∧
      ((es.flatMap fun e => [e.src, e.dst]).map σ).getD (2 * i + 1) fallback = σ es[i].dst := by
    intro es; induction es with
    | nil => intro i hi; simp at hi
    | cons e es ih =>
      intro i hi; cases i with
      | zero => simp
      | succ j => simpa [Nat.mul_succ, Nat.add_assoc] using ih j (by simpa using hi)
  simp only [checkLocal, List.all_eq_true, List.mem_iff_getElem, List.length_zipIdx,
    List.getElem_zipIdx, zero_add, Satisfies, queriedVertices]
  constructor
  · rintro h e ⟨i, hi, rfl⟩
    have hg := hget t.edges i hi; have hmem := h (t.edges[i], i) ⟨i, hi, rfl⟩
    rwa [hg.1, hg.2] at hmem
  · rintro h p ⟨i, hi, rfl⟩
    have hg := hget t.edges i hi; rw [hg.1, hg.2]; exact h t.edges[i] ⟨i, hi, rfl⟩

/-- `checkLocal` runs in polynomial time in `(t, answers)` (time `poly(q)` in walk length `q`). -/
@[fun_prop]
theorem isPolyTime_checkLocal {enc : C ↪ List Bool} {alphabet : α ↪ List Bool}
    {eval : C → α → α → Bool} (fallback : α)
    (heval : ComputableInPolyTime (fun p : C × α × α => eval p.1 p.2.1 p.2.2)
      (encEvalInput enc alphabet) encBool) :
    ComputableInPolyTime (fun p : WalkTest C × List α => p.1.checkLocal eval fallback p.2)
      (encProd (encoding enc) (encList alphabet)) encBool := by
  unfold checkLocal; polytime

end WalkTest

/-- An executable multi-edge walk CSP instance. -/
@[ext]
structure WalkCSP (C : Type) where
  /-- Number of variables (vertices). -/
  vertices : ℕ
  /-- Ordered list of walk tests. -/
  tests : List (WalkTest C)
  deriving DecidableEq, Repr

namespace WalkCSP

variable {C α : Type}

/-- Encode a `WalkCSP` as framed unary `vertices` followed by its framed list of walk tests. -/
enc_structure encoding (enc : C ↪ List Bool) : WalkCSP C where
  vertices : encUnary, tests : (encList (WalkTest.encoding enc))

attribute [fun_prop] encoding_vertices_polyTime encoding_tests_polyTime encoding_mk_polyTime

/-- All edge endpoints inside every test lie below the declared vertex count. -/
def WellFormed (W : WalkCSP C) : Prop :=
  ∀ t ∈ W.tests, ∀ e ∈ t.edges, e.src < W.vertices ∧ e.dst < W.vertices

/-- Defining equation for `WalkCSP.WellFormed`. -/
@[scoped grind =]
theorem wellFormed_iff (W : WalkCSP C) :
    W.WellFormed ↔ ∀ t ∈ W.tests, ∀ e ∈ t.edges, e.src < W.vertices ∧ e.dst < W.vertices := by rfl

/-- A `WalkCSP` is satisfiable when some labelling satisfies every test. -/
def Satisfiable (eval : C → α → α → Bool) (W : WalkCSP C) : Prop :=
  ∃ σ : ℕ → α, ∀ t ∈ W.tests, t.Satisfies eval σ

/-- Defining equation for `WalkCSP.Satisfiable`. -/
@[scoped grind =]
theorem satisfiable_iff (eval : C → α → α → Bool) (W : WalkCSP C) :
    W.Satisfiable eval ↔ ∃ σ : ℕ → α, ∀ t ∈ W.tests, t.Satisfies eval σ := by rfl

/-- Fraction of tests in `W` satisfied by `σ` (or `0` if `W.tests` is empty). -/
noncomputable def satFrac (eval : C → α → α → Bool) (W : WalkCSP C) (σ : ℕ → α) : ℝ :=
  ((W.tests.countP fun t => t.checkFn eval σ : ℕ) : ℝ) / W.tests.length

/-- Defining equation for `WalkCSP.satFrac`. -/
@[scoped grind =]
theorem satFrac_def (eval : C → α → α → Bool) (W : WalkCSP C) (σ : ℕ → α) :
    W.satFrac eval σ = ((W.tests.countP fun t => t.checkFn eval σ : ℕ) : ℝ) / W.tests.length := by
  rfl

/-- `satFrac` is at most `1`. -/
theorem satFrac_le_one (eval : C → α → α → Bool) (W : WalkCSP C) (σ : ℕ → α) :
    W.satFrac eval σ ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr List.countP_le_length) (Nat.cast_nonneg _)

/-- Maximum acceptance fraction of `W` over all labellings (or `0` when `α` is empty). -/
noncomputable def val (eval : C → α → α → Bool) (W : WalkCSP C) : ℝ :=
  open Classical in if Nonempty α then ⨆ σ : ℕ → α, W.satFrac eval σ else 0

/-- Defining equation for `WalkCSP.val`. -/
@[scoped grind =]
theorem val_def (eval : C → α → α → Bool) (W : WalkCSP C) :
    W.val eval = open Classical in if Nonempty α then ⨆ σ : ℕ → α, W.satFrac eval σ else 0 := by
  rfl

/-- `W.val eval` is bounded above by any uniform upper bound on `W.satFrac eval σ`. -/
theorem val_le_of_forall {c : ℝ} (hc : 0 ≤ c) (eval : C → α → α → Bool) (W : WalkCSP C)
    (h : ∀ σ : ℕ → α, W.satFrac eval σ ≤ c) : W.val eval ≤ c := by
  unfold val; split_ifs
  · exact ciSup_le h
  · exact hc

/-- A satisfiable nonempty `WalkCSP` achieves acceptance value `1`. -/
theorem val_eq_one_of_satisfiable {eval : C → α → α → Bool} {W : WalkCSP C}
    (hW : 0 < W.tests.length) (hsat : W.Satisfiable eval) : W.val eval = 1 := by
  obtain ⟨σ, hσ⟩ := hsat
  have hne : Nonempty α := ⟨σ 0⟩
  have hfrac : W.satFrac eval σ = 1 := by
    have hcnt : W.tests.countP (fun t => t.checkFn eval σ) = W.tests.length :=
      List.countP_eq_length.mpr fun t ht => (t.checkFn_eq_true_iff eval σ).mpr (hσ t ht)
    rw [satFrac, hcnt, div_self (Nat.cast_ne_zero.mpr hW.ne')]
  refine le_antisymm (W.val_le_of_forall zero_le_one eval (W.satFrac_le_one eval)) ?_
  rw [val, ite_eq_left hne, ← hfrac]
  exact le_ciSup ⟨1, Set.forall_mem_range.mpr (W.satFrac_le_one eval)⟩ σ

end WalkCSP

/-! ### Expander-walk PCP construction over `gabberGalil` -/

section Construction

variable {C α : Type}

/-- Edge assigned to grid vertex `(x, y)` on the `s × s` padded grid (dummy loop `⟨0, 0, truth⟩`
for padded slots `x * s + y ≥ g.edges.length`). -/
def paddedEdge (truth : C) (g : Graph C) (s : ℕ) (v : ℕ × ℕ) : Edge C :=
  g.edgeAt truth (v.1 * s + v.2)

/-- Defining equation for `paddedEdge`. -/
@[scoped grind =]
theorem paddedEdge_def (truth : C) (g : Graph C) (s : ℕ) (v : ℕ × ℕ) :
    paddedEdge truth g s v = g.edgeAt truth (v.1 * s + v.2) := by rfl

/-- Build the length-`(ds.length + 1)` walk test for starting vertex `v` and step list `ds`. -/
def mkWalkTest (truth : C) (g : Graph C) (s : ℕ) (v : ℕ × ℕ) (ds : List (Fin 4 × Bool)) :
    WalkTest C :=
  ⟨(gabberGalilWalkNat s v ds).map (paddedEdge truth g s)⟩

/-- Defining equation for `(mkWalkTest truth g s v ds).edges`. -/
@[simp, scoped grind =]
theorem edges_mkWalkTest (truth : C) (g : Graph C) (s : ℕ) (v : ℕ × ℕ) (ds : List (Fin 4 × Bool)) :
    (mkWalkTest truth g s v ds).edges = (gabberGalilWalkNat s v ds).map (paddedEdge truth g s) := by
  rfl

/-- The **expander-walk base PCP** over `gabberGalil`: pad `g`'s edges to `s ^ 2`
(`s = gridSide g.edges.length`) with dummy `truth` edges and emit one `WalkTest` per length-`steps`
walk `(v, ds)` on `gabberGalil s`. -/
def expanderWalkCSP (truth : C) (steps : ℕ) (g : Graph C) : WalkCSP C :=
  let s := gridSide g.edges.length
  let starts := (List.range s).product (List.range s)
  ⟨max g.vertices 1,
    (starts.product (walkStepLists steps)).map fun p => mkWalkTest truth g s p.1 p.2⟩

/-- The declared vertex count of `expanderWalkCSP` is `max g.vertices 1`. -/
@[simp, scoped grind =]
theorem vertices_expanderWalkCSP (truth : C) (steps : ℕ) (g : Graph C) :
    (expanderWalkCSP truth steps g).vertices = max g.vertices 1 := by rfl

/-- Defining equation for `(expanderWalkCSP truth steps g).tests`. -/
@[scoped grind =]
theorem tests_expanderWalkCSP (truth : C) (steps : ℕ) (g : Graph C) :
    (expanderWalkCSP truth steps g).tests =
      let s := gridSide g.edges.length
      (((List.range s).product (List.range s)).product (walkStepLists steps)).map fun p =>
        mkWalkTest truth g s p.1 p.2 := by rfl

/-- `expanderWalkCSP` emits `(gridSide g.edges.length) ^ 2 * 8 ^ steps` walk tests. -/
@[simp, scoped grind =]
theorem length_tests_expanderWalkCSP (truth : C) (steps : ℕ) (g : Graph C) :
    (expanderWalkCSP truth steps g).tests.length = gridSide g.edges.length ^ 2 * 8 ^ steps := by
  simp only [expanderWalkCSP, List.length_map]
  change (((List.range (gridSide g.edges.length) ×ˢ List.range (gridSide g.edges.length)) ×ˢ
    walkStepLists steps)).length = _
  simp [List.length_product, sq]

/-- `expanderWalkCSP` always has at least one test. -/
theorem length_tests_expanderWalkCSP_pos (truth : C) (steps : ℕ) (g : Graph C) :
    0 < (expanderWalkCSP truth steps g).tests.length := by
  rw [length_tests_expanderWalkCSP]; have := one_le_gridSide g.edges.length; positivity

/-- Every test in `expanderWalkCSP` checks exactly `steps + 1` edges. -/
theorem length_edges_mem_expanderWalkCSP (truth : C) (steps : ℕ) (g : Graph C)
    {t : WalkTest C} (ht : t ∈ (expanderWalkCSP truth steps g).tests) :
    t.edges.length = steps + 1 := by
  obtain ⟨⟨v, ds⟩, hmem, rfl⟩ := List.mem_map.mp ht
  simp [mem_walkStepLists_iff.mp (List.mem_product.mp hmem).2]

/-- Well-formed input graphs yield well-formed expander-walk CSP instances. -/
theorem wellFormed_expanderWalkCSP (truth : C) (steps : ℕ) {g : Graph C} (hg : g.WellFormed) :
    (expanderWalkCSP truth steps g).WellFormed := by
  intro t ht e he
  obtain ⟨⟨v, ds⟩, _, rfl⟩ := List.mem_map.mp ht
  obtain ⟨w, _, rfl⟩ := List.mem_map.mp he
  unfold paddedEdge Graph.edgeAt
  by_cases hlt : w.1 * gridSide g.edges.length + w.2 < g.edges.length
  · rw [List.getD_eq_getElem _ _ hlt]
    have h := hg _ (List.getElem_mem hlt)
    exact ⟨lt_of_lt_of_le h.1 (le_max_left _ _), lt_of_lt_of_le h.2 (le_max_left _ _)⟩
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]
    exact ⟨lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _),
      lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩

private theorem edgeGridCoords_spec {m : ℕ} (i : Fin m) :
    i.val / gridSide m < gridSide m ∧ i.val % gridSide m < gridSide m ∧
      i.val / gridSide m * gridSide m + i.val % gridSide m = i.val := by
  have hsq : i.val < gridSide m * gridSide m :=
    lt_of_lt_of_le i.isLt (by simpa [sq] using le_gridSide_sq m)
  exact ⟨Nat.div_lt_of_lt_mul hsq, Nat.mod_lt _ (one_le_gridSide m),
    by rw [Nat.mul_comm]; exact Nat.div_add_mod i.val (gridSide m)⟩

/-- **Completeness and qualitative soundness**: `expanderWalkCSP` is satisfiable iff `g` is
satisfiable, provided `truth` is universally accepting. -/
theorem satisfiable_expanderWalkCSP_iff (eval : C → α → α → Bool) (truth : C)
    (htruth : ∀ a b, eval truth a b = true) (steps : ℕ) (g : Graph C) :
    (expanderWalkCSP truth steps g).Satisfiable eval ↔ (g.toGraph eval).Satisfiable := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun i => ?_⟩
    let s := gridSide g.edges.length
    obtain ⟨hdiv, hmod, hidx⟩ := edgeGridCoords_spec i
    have ht_mem : mkWalkTest truth g s (i.val / s, i.val % s) (List.replicate steps (0, false)) ∈
        (expanderWalkCSP truth steps g).tests :=
      List.mem_map.mpr ⟨_, List.mem_product.mpr ⟨List.mem_product.mpr
        ⟨List.mem_range.mpr hdiv, List.mem_range.mpr hmod⟩,
        mem_walkStepLists_iff.mpr List.length_replicate⟩, rfl⟩
    have hhead : paddedEdge truth g s (i.val / s, i.val % s) ∈
        (mkWalkTest truth g s (i.val / s, i.val % s) (List.replicate steps (0, false))).edges :=
      List.mem_map.mpr ⟨(i.val / s, i.val % s),
        by cases steps <;> simp [List.replicate_succ], rfl⟩
    simpa [s, paddedEdge, Graph.edgeAt, hidx, List.getD_eq_getElem _ _ i.isLt,
      ConstraintGraph.Satisfies, Graph.toGraph] using hσ _ ht_mem _ hhead
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, fun t ht e he => ?_⟩
    obtain ⟨⟨v, ds⟩, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp he
    unfold paddedEdge Graph.edgeAt
    by_cases hlt : w.1 * gridSide g.edges.length + w.2 < g.edges.length
    · rw [List.getD_eq_getElem _ _ hlt]
      simpa [ConstraintGraph.Satisfies, Graph.toGraph] using hσ ⟨_, hlt⟩
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact htruth _ _

/-! ### Quantitative hitting-property soundness via `gabberGalil` -/

/-- Torus vertices whose assigned padded edge is satisfied by `σ`. -/
def satGridVertices (eval : C → α → α → Bool) (truth : C) (g : Graph C) (σ : ℕ → α) :
    Finset (ZMod (gridSide g.edges.length) × ZMod (gridSide g.edges.length)) :=
  univ.filter fun v =>
    let e := paddedEdge truth g (gridSide g.edges.length) (v.1.val, v.2.val)
    eval e.constraint (σ e.src) (σ e.dst) = true

/-- Membership characterization for `satGridVertices`. -/
@[simp, scoped grind =]
theorem mem_satGridVertices (eval : C → α → α → Bool) (truth : C) (g : Graph C) (σ : ℕ → α)
    (v : ZMod (gridSide g.edges.length) × ZMod (gridSide g.edges.length)) :
    v ∈ satGridVertices eval truth g σ ↔
      let e := paddedEdge truth g (gridSide g.edges.length) (v.1.val, v.2.val)
      eval e.constraint (σ e.src) (σ e.dst) = true := by simp [satGridVertices]

/-- A length-`steps` walk test passes iff every vertex along `(gabberGalil s).walkAt` lies in
`satGridVertices`. -/
theorem checkFn_mkWalkTest_ofFn_iff (eval : C → α → α → Bool) (truth : C) (steps : ℕ) (g : Graph C)
    (σ : ℕ → α) (v : ZMod (gridSide g.edges.length) × ZMod (gridSide g.edges.length))
    (k : Fin steps → Fin 4 × Bool) :
    (mkWalkTest truth g (gridSide g.edges.length) (v.1.val, v.2.val)
        (List.ofFn k)).checkFn eval σ = true ↔
      ∀ i ≤ steps, (gabberGalil (gridSide g.edges.length)).walkAt (v, k) i ∈
        satGridVertices eval truth g σ := by
  have hwalk (i : ℕ) (hi : i ≤ steps) :
      (gabberGalil (gridSide g.edges.length)).walkAt
          (v, fun j : Fin (List.ofFn k).length => (List.ofFn k)[j]) i =
        (gabberGalil (gridSide g.edges.length)).walkAt (v, k) i := by
    induction i with
    | zero => rfl
    | succ m ih =>
      have hm : m < steps := Nat.lt_of_succ_le hi
      rw [(gabberGalil _).walkAt_succ_of_lt _ (by simpa using hm),
        (gabberGalil _).walkAt_succ_of_lt _ hm, ih hm.le]; simp
  rw [WalkTest.checkFn_eq_true_iff, WalkTest.Satisfies]
  refine ⟨fun h i hi => ?_, fun h e he => ?_⟩
  · have hlt : i < (gabberGalilWalkNat (gridSide g.edges.length) (v.1.val, v.2.val)
        (List.ofFn k)).length := by simp [hi]
    have he := h _ (List.mem_map.mpr ⟨_, List.getElem_mem hlt, rfl⟩)
    rw [getElem_gabberGalilWalkNat v (List.ofFn k) hlt, hwalk i hi] at he
    exact (mem_satGridVertices eval truth g σ _).mpr he
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hi' : i ≤ steps := by
      have := length_gabberGalilWalkNat (gridSide g.edges.length) (v.1.val, v.2.val) (List.ofFn k)
      simp only [List.length_ofFn] at this; omega
    rw [getElem_gabberGalilWalkNat v (List.ofFn k) hi, hwalk i hi']
    exact (mem_satGridVertices eval truth g σ _).mp (h i hi')

/-- If `g` has unsatisfiability value `≥ δ > 0`, `satGridVertices` has density `≤ 1 - δ / 4`. -/
theorem dens_satGridVertices_le (eval : C → α → α → Bool) (truth : C) (g : Graph C)
    {δ : ℝ} (hδ : 0 < δ) (hgap : δ ≤ (g.toGraph eval).unsatVal) (σ : ℕ → α) :
    (dens (satGridVertices eval truth g σ) : ℝ) ≤ 1 - δ / 4 := by
  have hm : 0 < g.edges.length := by
    by_contra hm0
    have : IsEmpty (Fin g.edges.length) := by rw [Nat.eq_zero_of_not_pos hm0]; exact Fin.isEmpty
    have : Nonempty (ℕ → α) := ⟨σ⟩
    linarith [(g.toGraph eval).unsatVal_of_isEmpty]
  let s := gridSide g.edges.length
  set B := satGridVertices eval truth g σ
  have hunsat : δ * g.edges.length ≤ #((g.toGraph eval).unsatEdges σ) := by
    have h1 := (g.toGraph eval).unsatVal_le σ; have h2 := (g.toGraph eval).card_mul_unsatFrac σ
    rw [Fintype.card_fin] at h2; nlinarith
  have hbad_ge : (#((g.toGraph eval).unsatEdges σ) : ℝ) ≤ (#(Bᶜ) : ℝ) := by
    refine mod_cast Finset.card_le_card_of_injOn
      (fun i : Fin g.edges.length => (((i.val / s : ℕ) : ZMod s), ((i.val % s : ℕ) : ZMod s)))
      (fun i hi => ?_) (fun i _ j _ hij => ?_)
    · obtain ⟨hdiv, hmod, hidx⟩ := edgeGridCoords_spec i
      simp only [Finset.mem_coe, mem_compl, mem_satGridVertices, s, ZMod.val_natCast_of_lt hdiv,
        ZMod.val_natCast_of_lt hmod, paddedEdge, Graph.edgeAt, hidx,
        List.getD_eq_getElem _ _ i.isLt, B]
      simpa [ConstraintGraph.mem_unsatEdges, ConstraintGraph.Satisfies, Graph.toGraph] using hi
    · obtain ⟨hd_i, hm_i, hidx_i⟩ := edgeGridCoords_spec i
      obtain ⟨hd_j, hm_j, hidx_j⟩ := edgeGridCoords_spec j
      have h1 := congrArg (fun p : ZMod s × ZMod s => p.1.val) hij
      have h2 := congrArg (fun p : ZMod s × ZMod s => p.2.val) hij
      rw [ZMod.val_natCast_of_lt hd_i, ZMod.val_natCast_of_lt hd_j] at h1
      rw [ZMod.val_natCast_of_lt hm_i, ZMod.val_natCast_of_lt hm_j] at h2
      exact Fin.ext (by rw [← hidx_i, ← hidx_j, h1, h2])
  have hcard_sum : #B + #(Bᶜ) = s ^ 2 := by
    have hc := Finset.card_add_card_compl B; rwa [Fintype.card_prod, ZMod.card, ← sq] at hc
  have hs4 := gridSide_sq_le_four_mul hm
  have hspos : (0 : ℝ) < s ^ 2 := by have := one_le_gridSide g.edges.length; positivity
  rw [nnratCast_dens, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow, div_le_iff₀ hspos]
  cast_nlinarith

/-- The satisfaction fraction of `expanderWalkCSP` equals the `gabberGalil` walk density of
remaining inside `satGridVertices`. -/
theorem satFrac_expanderWalkCSP_eq_dens (eval : C → α → α → Bool) (truth : C) (steps : ℕ)
    (g : Graph C) (σ : ℕ → α) :
    (expanderWalkCSP truth steps g).satFrac eval σ =
      (dens {p : (ZMod (gridSide g.edges.length) × ZMod (gridSide g.edges.length)) ×
        (Fin steps → Fin 4 × Bool) |
        ∀ i ≤ steps, (gabberGalil (gridSide g.edges.length)).walkAt p i ∈
          satGridVertices eval truth g σ} : ℝ) := by
  set s := gridSide g.edges.length
  let pList := ((List.range s).product (List.range s)).product (walkStepLists steps)
  have hnodup : pList.Nodup :=
    (List.nodup_range.product List.nodup_range).product (nodup_walkStepLists steps)
  have hcnt : (expanderWalkCSP truth steps g).tests.countP (fun t => t.checkFn eval σ) =
      #{p : (ZMod s × ZMod s) × (Fin steps → Fin 4 × Bool) |
        ∀ i ≤ steps, (gabberGalil s).walkAt p i ∈ satGridVertices eval truth g σ} := by
    rw [expanderWalkCSP, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hnodup.filter _), List.toFinset_filter]
    refine (Finset.card_bij
      (fun (p : (ZMod s × ZMod s) × (Fin steps → Fin 4 × Bool)) _ =>
        ((p.1.1.val, p.1.2.val), List.ofFn p.2))
      (fun p hp => mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_product.mpr
        ⟨List.mem_product.mpr ⟨List.mem_range.mpr (ZMod.val_lt _),
          List.mem_range.mpr (ZMod.val_lt _)⟩, mem_walkStepLists_iff.mpr List.length_ofFn⟩),
        (checkFn_mkWalkTest_ofFn_iff eval truth steps g σ p.1 p.2).mpr (mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h => Prod.ext
        (Prod.ext (ZMod.val_injective s (congrArg (fun q => q.1.1) h))
          (ZMod.val_injective s (congrArg (fun q => q.1.2) h)))
        (List.ofFn_injective (congrArg Prod.snd h)))
      (fun q hq => ?_)).symm
    obtain ⟨hq_mem, hchk⟩ := mem_filter.mp hq
    obtain ⟨hv, hds⟩ := List.mem_product.mp (List.mem_toFinset.mp hq_mem)
    obtain ⟨hx, hy⟩ := List.mem_product.mp hv
    have hlen : q.2.length = steps := mem_walkStepLists_iff.mp hds
    let p : (ZMod s × ZMod s) × (Fin steps → Fin 4 × Bool) :=
      (((q.1.1 : ZMod s), (q.1.2 : ZMod s)), fun j => q.2[j.val]'(by omega))
    have heq1 : (p.1.1.val, p.1.2.val) = q.1 := Prod.ext
      (ZMod.val_natCast_of_lt (List.mem_range.mp hx))
      (ZMod.val_natCast_of_lt (List.mem_range.mp hy))
    have heq2 : List.ofFn p.2 = q.2 := List.ext_getElem (by simp [hlen]) fun j _ _ => by simp [p]
    exact ⟨p, mem_filter.mpr ⟨mem_univ _,
      (checkFn_mkWalkTest_ofFn_iff eval truth steps g σ p.1 p.2).mp (by rwa [heq1, heq2])⟩,
      Prod.ext heq1 heq2⟩
  rw [WalkCSP.satFrac, hcnt, length_tests_expanderWalkCSP, nnratCast_dens, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    ZMod.card, Fintype.card_fin, ← sq]

/-- **Hitting-property soundness bound**: every labelling satisfies at most
`(1 - δ / 96) ^ (steps + 1)` of the tests when `(g.toGraph eval).unsatVal ≥ δ > 0`. -/
theorem satFrac_expanderWalkCSP_le (eval : C → α → α → Bool) (truth : C) (steps : ℕ) (g : Graph C)
    {δ : ℝ} (hδ : 0 < δ) (hgap : δ ≤ (g.toGraph eval).unsatVal) (σ : ℕ → α) :
    (expanderWalkCSP truth steps g).satFrac eval σ ≤ (1 - δ / 96) ^ (steps + 1) := by
  set s := gridSide g.edges.length
  have hB := dens_satGridVertices_le eval truth g hδ hgap σ
  have hhit := (gabberGalil s).dens_filter_forall_walkAt_mem_le_pow
    (B := fun _ => satGridVertices eval truth g σ) (μ := 1 - δ / 4) (fun _ => hB)
    (by linarith) steps
  have hspec := spectralExpansion_gabberGalil_le s
  have hδ1 : δ ≤ 1 := hgap.trans (g.toGraph eval).unsatVal_le_one
  have hsp0 := (gabberGalil s).spectralExpansion_nonneg
  rw [satFrac_expanderWalkCSP_eq_dens]
  exact hhit.trans (pow_le_pow_left₀ (by nlinarith) (by nlinarith) (steps + 1))

/-- Value-level soundness bound for `expanderWalkCSP`. -/
theorem val_expanderWalkCSP_le (eval : C → α → α → Bool) (truth : C) (steps : ℕ) (g : Graph C)
    {δ : ℝ} (hδ : 0 < δ) (hgap : δ ≤ (g.toGraph eval).unsatVal) :
    (expanderWalkCSP truth steps g).val eval ≤ (1 - δ / 96) ^ (steps + 1) := by
  have hδ1 : δ ≤ 1 := hgap.trans (g.toGraph eval).unsatVal_le_one
  exact WalkCSP.val_le_of_forall (pow_nonneg (by linarith) _) eval _
    (satFrac_expanderWalkCSP_le eval truth steps g hδ hgap)

/-- `⌈96 / δ⌉₊ * k` steps drive `(1 - δ / 96) ^ (steps + 1)` below `(1 / 2) ^ k`. -/
theorem one_sub_div_96_pow_le_half_pow {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    (1 - δ / 96) ^ (⌈96 / δ⌉₊ * k + 1) ≤ (1 / 2 : ℝ) ^ k := by
  set M := ⌈96 / δ⌉₊
  have hM : (96 / δ : ℝ) ≤ M := Nat.le_ceil (96 / δ)
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hstep : 1 - δ / 96 ≤ Real.exp (-(1 / (M : ℝ))) := by
    have h1 : 1 / (M : ℝ) ≤ δ / 96 := (div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 96)).mpr
      (by linarith [(div_le_iff₀ hδ).mp hM])
    exact (by linarith : 1 - δ / 96 ≤ -(1 / (M : ℝ)) + 1).trans (Real.add_one_le_exp _)
  calc (1 - δ / 96) ^ (M * k + 1)
      ≤ (1 - δ / 96) ^ (M * k) := by
        rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg (by linarith) _) (by linarith)
    _ ≤ (Real.exp (-(1 / (M : ℝ)))) ^ (M * k) := pow_le_pow_left₀ (by linarith) hstep _
    _ = (Real.exp (-1)) ^ k := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; push_cast
        field_simp [hMpos.ne']
    _ ≤ (1 / 2 : ℝ) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le (by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (by norm_num)
          (lt_trans (by norm_num) Real.exp_one_gt_d9).le) k

/-! ### Uniform polynomial-time construction certificates -/

/-- **Uniform polynomial-time expander-walk PCP construction**: runs in polynomial time for any
step schedule `steps x ≤ c * log₂ (|E(graph x)| + 1) + d`. -/
theorem isPolyTime_expanderWalkCSP_of_le_log {Input : Type} {enc : C ↪ List Bool}
    {input : Input ↪ List Bool} {graph : Input → Graph C} {steps : Input → ℕ}
    (truth : C) (c d : ℕ)
    (hgraph : ComputableInPolyTime graph input (Graph.encoding enc))
    (hsteps : ComputableInPolyTime steps input encUnary)
    (hle : ∀ x, steps x ≤ c * Nat.log 2 ((graph x).edges.length + 1) + d) :
    ComputableInPolyTime (fun x => expanderWalkCSP truth (steps x) (graph x))
      input (WalkCSP.encoding enc) := by
  let encV := encProd encUnary encUnary
  let encPair := encProd encV encWalkSteps
  have hs : ComputableInPolyTime (fun x => gridSide (graph x).edges.length) input encUnary :=
    isPolyTime_gridSide.comp (by polytime)
  have hstepsList := isPolyTime_walkStepLists_of_le_log c d hsteps (by polytime) hle
  have hpairs : ComputableInPolyTime
      (fun x => ((List.range (gridSide (graph x).edges.length)).product
        (List.range (gridSide (graph x).edges.length))).product (walkStepLists (steps x)))
      input (encList encPair) := by unfold List.product; polytime
  have hmk : ComputableInPolyTime
      (fun q : Input × ((ℕ × ℕ) × List (Fin 4 × Bool)) =>
        mkWalkTest truth (graph q.1) (gridSide (graph q.1).edges.length) q.2.1 q.2.2)
      (encProd input encPair) (WalkTest.encoding enc) := by
    have hwalk := isPolyTime_gabberGalilWalkNat.comp (by polytime :
      ComputableInPolyTime (fun q : Input × ((ℕ × ℕ) × List (Fin 4 × Bool)) =>
        (gridSide (graph q.1).edges.length, q.2.1, q.2.2))
        (encProd input encPair) (encProd encUnary encPair))
    have hpad : ComputableInPolyTime
        (fun r : (Input × ((ℕ × ℕ) × List (Fin 4 × Bool))) × (ℕ × ℕ) =>
          paddedEdge truth (graph r.1.1) (gridSide (graph r.1.1).edges.length) r.2)
        (encProd (encProd input encPair) encV) (Edge.encoding enc) :=
      Graph.isPolyTime_edgeAt (by polytime) (by polytime) truth
    exact WalkTest.encoding_mk_polyTime enc (ComputableInPolyTime.mapWithInput hwalk hpad)
  exact WalkCSP.encoding_mk_polyTime enc
    (ComputableInPolyTime.unary_max' (by polytime) (.const 1))
    (ComputableInPolyTime.mapWithInput hpairs hmk)

/-- For any fixed step count `steps`, `expanderWalkCSP truth steps` is polynomial-time. -/
@[fun_prop]
theorem isPolyTime_expanderWalkCSP (enc : C ↪ List Bool) (truth : C) (steps : ℕ) :
    ComputableInPolyTime (expanderWalkCSP truth steps)
      (Graph.encoding enc) (WalkCSP.encoding enc) :=
  isPolyTime_expanderWalkCSP_of_le_log truth 0 steps .id' (.const steps) (fun _ => by simp)

end Construction

/-! ### Non-vacuity and boundary witnesses -/

private example : gridSide 0 = 1 ∧ gridSide 1 = 1 ∧ gridSide 5 = 3 := by
  refine ⟨gridSide_zero, gridSide_one, ?_⟩
  rw [gridSide_def, ite_eq_right (by omega : ¬(5 ≤ 1)), show 5 - 1 = 2 * 2 by rfl, Nat.sqrt_eq]

private example :
    gabberGalilStepNat 3 (1, 2) (0, false) = (0, 2) ∧
      gabberGalilStepNat 3 (0, 2) (0, true) = (1, 2) := by decide

private example : (1 - (1 / 2 : ℝ) / 96) ^ (⌈96 / (1 / 2 : ℝ)⌉₊ * 4 + 1) ≤ (1 / 2 : ℝ) ^ 4 :=
  one_sub_div_96_pow_le_half_pow (by norm_num) (by norm_num) 4

end Cslib.PCP.Subconstant

namespace Cslib.Complexity

open Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded Cslib.PCP.Subconstant Turing.MultiTapeTM

/-- The gap problem of **bounded-arity multi-edge walk CSP** with at least one test, at most `q`
edges per test, perfect completeness, and soundness `s`. -/
@[expose] noncomputable def GapWalkCSP (α : Type) (q : ℕ) (s : ℝ) :
    PromiseProblem (WalkCSP (α → α → Bool)) :=
  (PromiseProblem.gapMax (fun W => W.val id) (fun _ => 1) (fun _ => s)).restrict
    {W | 0 < W.tests.length ∧ ∀ t ∈ W.tests, t.edges.length ≤ q}

/-- `GapWalkCSP` yes-instances are nonempty `q`-bounded walk CSPs of acceptance value `1`. -/
@[simp]
theorem mem_yes_GapWalkCSP {α : Type} {q : ℕ} {s : ℝ} {W : WalkCSP (α → α → Bool)} :
    W ∈ (GapWalkCSP α q s).yes ↔
      1 ≤ W.val id ∧ 0 < W.tests.length ∧ ∀ t ∈ W.tests, t.edges.length ≤ q := by
  simp [GapWalkCSP]

/-- For `s < 1`, `GapWalkCSP` no-instances are nonempty `q`-bounded walk CSPs of acceptance value
at most `s`. -/
@[simp]
theorem mem_no_GapWalkCSP {α : Type} {q : ℕ} {s : ℝ} {W : WalkCSP (α → α → Bool)} (hs : s < 1) :
    W ∈ (GapWalkCSP α q s).no ↔
      W.val id ≤ s ∧ 0 < W.tests.length ∧ ∀ t ∈ W.tests, t.edges.length ≤ q := by
  simp [GapWalkCSP, PromiseProblem.mem_no_gapMax_of_lt (c := fun _ => (1 : ℝ)) (s := fun _ => s) hs]

/-- `GapTwoCSP` reduces in polynomial time to `(steps + 1)`-edge `GapWalkCSP` with soundness
`(1 - δ / 96) ^ (steps + 1)`. -/
theorem polyTimeReducible_GapTwoCSP_GapWalkCSP {α : Type} [Fintype α]
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (steps : ℕ) :
    PromiseProblem.PolyTimeReducible (Graph.encoding encConstraintTable)
      (WalkCSP.encoding encConstraintTable)
      (GapTwoCSP α (1 - δ)) (GapWalkCSP α (steps + 1) ((1 - δ / 96) ^ (steps + 1))) := by
  refine ⟨expanderWalkCSP (fun _ _ => true) steps,
    isPolyTime_expanderWalkCSP encConstraintTable (fun _ _ => true) steps, fun g hg => ?_,
    fun g hg => ?_⟩
  · rw [mem_yes_GapWalkCSP]
    have hsat := (satisfiable_expanderWalkCSP_iff id (fun _ _ => true) (fun _ _ => rfl)
      steps g).mpr (mem_yes_GapTwoCSP.mp hg)
    refine ⟨?_, length_tests_expanderWalkCSP_pos _ _ _,
      fun t ht => (length_edges_mem_expanderWalkCSP _ _ _ ht).le⟩
    rw [WalkCSP.val_eq_one_of_satisfiable (length_tests_expanderWalkCSP_pos _ _ _) hsat]
  · have hs1 : (1 - δ / 96) ^ (steps + 1) < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero steps)
    rw [mem_no_GapWalkCSP hs1]
    exact ⟨val_expanderWalkCSP_le id (fun _ _ => true) steps g hδ
        (by linarith [(mem_no_GapTwoCSP (by linarith)).mp hg]),
      length_tests_expanderWalkCSP_pos _ _ _,
      fun t ht => (length_edges_mem_expanderWalkCSP _ _ _ ht).le⟩

/-- **Bounded-arity walk CSP is NP-hard at arbitrarily small soundness `ε ∈ (0, 1)`**. -/
theorem exists_GapWalkCSP_npHard {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ steps : ℕ,
      PromiseProblem.NPHard (WalkCSP.encoding encConstraintTable)
        (GapWalkCSP SelectedAlphabet (steps + 1) ε) ∧
        (1 - (1 / (2 : ℝ) ^ 61) / 96) ^ (steps + 1) ≤ ε := by
  have hδ : (0 : ℝ) < 1 / 2 ^ 61 := by positivity
  have hδ1 : (1 / (2 : ℝ) ^ 61) ≤ 1 := by norm_num
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  let steps := ⌈96 / (1 / (2 : ℝ) ^ 61)⌉₊ * k
  have hbound : (1 - (1 / (2 : ℝ) ^ 61) / 96) ^ (steps + 1) ≤ ε :=
    (one_sub_div_96_pow_le_half_pow hδ hδ1 k).trans hk.le
  refine ⟨steps, ?_, hbound⟩
  have hred := GapTwoCSP_npHard.trans
    (polyTimeReducible_GapTwoCSP_GapWalkCSP (α := SelectedAlphabet) hδ hδ1 steps)
  refine hred.mono (fun _ h => h) fun W hW => ?_
  have hs1 : (1 - (1 / (2 : ℝ) ^ 61) / 96) ^ (steps + 1) < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (Nat.succ_ne_zero steps)
  obtain ⟨hval, hpos, hlen⟩ := (mem_no_GapWalkCSP hs1).mp hW
  exact (mem_no_GapWalkCSP hε1).mpr ⟨hval.trans hbound, hpos, hlen⟩

/-- Fixed number of `gabberGalil` walk steps per bit of soundness reduction on `gapGraph`. -/
@[expose] def gapGraphStepsPerBit : ℕ := 96 * 2 ^ 61

/-- `gapGraphStepsPerBit = ⌈96 / 2⁻⁶¹⌉₊`. -/
@[simp, scoped grind =]
theorem gapGraphStepsPerBit_eq_ceil :
    (gapGraphStepsPerBit : ℕ) = ⌈96 / (1 / (2 : ℝ) ^ 61)⌉₊ := by
  have h : (96 / (1 / (2 : ℝ) ^ 61)) = ((96 * 2 ^ 61 : ℕ) : ℝ) := by push_cast; ring
  rw [gapGraphStepsPerBit, h, Nat.ceil_natCast]

/-- **Uniform polynomial-time subconstant-soundness base PCP from SAT**: for any polynomial-time
bit schedule `k` (with binary `encCNF` input and unary output) satisfying
`gapGraphStepsPerBit * k φ ≤ c * log₂ (|E(gapGraph φ)| + 1) + d`, composing `gapGraph` with
`expanderWalkCSP` runs in polynomial time, preserves satisfiability, and drives unsatisfiable
formulas to acceptance value at most `(1 / 2) ^ (k φ)`. -/
theorem subconstantWalkCSP_of_gapGraph {k : CNF ℕ → ℕ} (c d : ℕ)
    (hk : ComputableInPolyTime k encCNF encUnary)
    (hle : ∀ φ, gapGraphStepsPerBit * k φ ≤ c * Nat.log 2 ((gapGraph φ).edges.length + 1) + d) :
    let reduce (φ : CNF ℕ) : WalkCSP (SelectedAlphabet → SelectedAlphabet → Bool) :=
      expanderWalkCSP (fun _ _ => true) (gapGraphStepsPerBit * k φ) (gapGraph φ)
    ComputableInPolyTime reduce encCNF (WalkCSP.encoding encConstraintTable) ∧
      (∀ φ, (reduce φ).WellFormed) ∧
      (∀ φ, (reduce φ).Satisfiable id ↔ φ.Satisfiable) ∧
      (∀ φ, ¬ φ.Satisfiable → (reduce φ).val id ≤ (1 / 2 : ℝ) ^ k φ) ∧
      (∀ φ, ∀ t ∈ (reduce φ).tests, t.edges.length = gapGraphStepsPerBit * k φ + 1) := by
  intro reduce
  refine ⟨isPolyTime_expanderWalkCSP_of_le_log (fun _ _ => true) c d
      (isPolyTime_gapGraph .id') (ComputableInPolyTime.unary_mul' (.const _) hk) hle,
    fun φ => wellFormed_expanderWalkCSP _ _ (wellFormed_gapGraph φ),
    fun φ => (satisfiable_expanderWalkCSP_iff id _ (fun _ _ => rfl) _ _).trans
      (satisfiable_gapGraph_iff φ),
    fun φ hunsat => ?_, fun φ _ ht => length_edges_mem_expanderWalkCSP _ _ _ ht⟩
  have hgap : (1 / (2 : ℝ) ^ 61) ≤ ((gapGraph φ).toGraph id).unsatVal := by
    simpa [ConstraintGraph.Amplification.Arithmetic.gap] using gap_le_unsatVal_gapGraph φ hunsat
  have hdecay := one_sub_div_96_pow_le_half_pow (δ := 1 / (2 : ℝ) ^ 61)
    (by positivity) (by norm_num) (k φ)
  rw [← gapGraphStepsPerBit_eq_ceil] at hdecay
  exact (val_expanderWalkCSP_le id (fun _ _ => true) (gapGraphStepsPerBit * k φ)
    (gapGraph φ) (by positivity) hgap).trans hdecay

/-! ### Bounded-arity `GapWalkCSP` and growing-schedule SAT witnesses -/

private example :
    let eTrue : Edge (Bool → Bool → Bool) := ⟨0, 0, fun _ _ => true⟩
    let eFalse : Edge (Bool → Bool → Bool) := ⟨0, 0, fun _ _ => false⟩
    WalkCSP.mk 1 [⟨[eTrue]⟩] ∈ (GapWalkCSP Bool 1 (1 / 2)).yes ∧
      WalkCSP.mk 1 [⟨[eFalse]⟩] ∈ (GapWalkCSP Bool 1 (1 / 2)).no ∧
      WalkCSP.mk 1 [] ∉ (GapWalkCSP Bool 1 (1 / 2)).yes ∧
      WalkCSP.mk 1 [] ∉ (GapWalkCSP Bool 1 (1 / 2)).no ∧
      WalkCSP.mk 1 [⟨[eTrue, eTrue]⟩] ∉ (GapWalkCSP Bool 1 (1 / 2)).yes := by
  intro eTrue eFalse
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_yes_GapWalkCSP]
    refine ⟨?_, by simp, by simp⟩
    rw [WalkCSP.val_eq_one_of_satisfiable (by simp)
      ⟨fun _ => false, by simp [WalkTest.Satisfies, eTrue]⟩]
  · rw [mem_no_GapWalkCSP (by norm_num)]
    refine ⟨WalkCSP.val_le_of_forall (by norm_num) id _ fun σ => ?_, by simp, by simp⟩
    simp [WalkCSP.satFrac, WalkTest.checkFn, eFalse]
  · simp [mem_yes_GapWalkCSP]
  · rw [mem_no_GapWalkCSP (by norm_num)]; simp
  · simp [mem_yes_GapWalkCSP]

private example :
    let k (φ : CNF ℕ) : ℕ := Nat.log 2 ((gapGraph φ).edges.length + 1)
    let reduce (φ : CNF ℕ) : WalkCSP (SelectedAlphabet → SelectedAlphabet → Bool) :=
      expanderWalkCSP (fun _ _ => true) (gapGraphStepsPerBit * k φ) (gapGraph φ)
    ComputableInPolyTime reduce encCNF (WalkCSP.encoding encConstraintTable) ∧
      (∀ φ, (reduce φ).Satisfiable id ↔ φ.Satisfiable) ∧
      (∀ φ, ¬ φ.Satisfiable → (reduce φ).val id ≤ (1 / 2 : ℝ) ^ k φ) ∧
      (∀ N : ℕ, ∃ φ : CNF ℕ, N ≤ k φ) := by
  intro k reduce
  have hk : ComputableInPolyTime k encCNF encUnary :=
    ComputableInPolyTime.unary_log_two.comp
      (by polytime : ComputableInPolyTime (fun φ : CNF ℕ => (gapGraph φ).edges.length + 1)
        encCNF encUnary)
  have hsub :=
    subconstantWalkCSP_of_gapGraph (k := k) gapGraphStepsPerBit 0 hk (fun _ => by simp [k])
  refine ⟨hsub.1, hsub.2.2.1, hsub.2.2.2.1, fun N => ?_⟩
  let φ : CNF ℕ := List.replicate (2 ^ N) []
  refine ⟨φ, ?_⟩
  have hlen3 : φ.to3CNF.length = 2 ^ N := by simp [φ, CNF.length_to3CNF]
  have hg : 2 ^ N ≤ ((Graph.ofCompactCNF φ.to3CNF).composeSelectedEnumerated).edges.length := by
    rw [Graph.length_edges_composeSelectedEnumerated, Graph.length_edges_ofCompactCNF, hlen3,
      Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by
      have := Fintype.card_pos (α := Fin 5 × Cslib.PCP.HadamardTester.Rand (Fin 3 → Bool))
      positivity)
  have hamp : 2 ^ N ≤ (gapGraph φ).edges.length := by
    rw [gapGraph]; unfold Graph.arithmeticAmplify
    rw [@Graph.length_edges_amplifyIter]
    have ha : 0 < Graph.amplifyEdgeFactor SelectedAlphabet
        (Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257)
        Cslib.PCP.ConstraintGraph.Amplification.Arithmetic.walkLength
        Cslib.PCP.ConstraintGraph.Amplification.Arithmetic.killRate := by
      classical
      have := Fintype.ofFinite (Graph.PowerAlphabet
        (Cslib.RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257) SelectedAlphabet
        Cslib.PCP.ConstraintGraph.Amplification.Arithmetic.walkLength)
      unfold Graph.amplifyEdgeFactor
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) Nat.card_pos) Nat.card_pos)
        (by decide)
    exact hg.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos ha))
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) (hamp.trans (Nat.le_succ _))

end Cslib.Complexity
