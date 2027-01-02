/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Specialize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time analogue of Kleene's second recursion theorem

This module proves a **polynomial-time analogue of Kleene's second recursion theorem** with
explicit step-count transfer and quadratic encoded description lengths in native
`Turing.MultiTapeTM.Universal` (cf. [Sipser, 3rd ed., §6.1, Theorem 6.3, p. 248 and Theorem 6.8,
p. 252][Sipser2013]; [Moschovakis, pp. 189-190][Moschovakis2010];
[Kleene, §2, p. 153][Kleene1938]), complementing the unrestricted computability recursion theorem
in `CslibFrontier/Computability/Machines/Turing/MultiTape/Halting/Rice.lean` and building on the
description-size bounds in `SMNBounds.lean` and `Specialize.lean`. Because the hypotheses restrict
`F` to `ComputableInPolyTime` and equate `runWord` bit-word runs (rather than arbitrary
`IsComputable` `List ℕ` behaviors), these theorems are polynomial-time variants with step-count
transfer rather than logical generalizations of the unrestricted computability statement.

For any polynomial-time description transformer `F : Desc × α → Desc`,
`Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint_param` constructs a polynomial-time family
`e : α → Desc` whose description length grows quadratically in `(encP p).length + 1`, whose
`runWord` input-output behavior agrees identically with `F (e p, p)`, and which transfers any
`t`-step run of `F (e p, p)` to a run of `e p` within `C * (t + (encP p).length + x.length + 1) ^ K`
steps. Specializing to `Unit` yields the non-parametric fixed-point variant
`Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint`. For total polynomial-time self-referential
functions `body : Desc × α → List Bool`,
`Turing.MultiTapeTM.Universal.exists_polyTime_selfRef` realizes `a ↦ body (e, a)` directly through
`Universal.specialize` without universal search overhead.

## Main results

* `Turing.MultiTapeTM.Universal.exists_runWord_isSome_iff_halts`,
  `Turing.MultiTapeTM.Universal.runWord_hardwire`,
  `Turing.MultiTapeTM.Universal.runWord_specialize`: halting equivalence and exact step-count
  transfer for `runWord` under `hardwire` and `specialize`.
* `Turing.MultiTapeTM.Universal.exists_desc_of_polyTime`: realizes any polynomial-time bit-output
  function as a `Desc` with an explicit polynomial `runWord` clock.
* `Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint_param`,
  `Turing.MultiTapeTM.Universal.exists_kleene_fixedPoint`: parametric and non-parametric
  polynomial-time analogues of Kleene's fixed-point theorem with explicit polynomial step-count
  transfer.
* `Turing.MultiTapeTM.Universal.exists_polyTime_selfRef`: direct self-referential polynomial-time
  machine construction.

## References

* [M. Sipser, *Introduction to the Theory of Computation* (3rd ed.), §6.1, Theorem 6.3, p. 248 and
  Theorem 6.8, p. 252][Sipser2013]
* [Y. N. Moschovakis, *Kleene's Amazing Second Recursion Theorem*, pp. 189-190][Moschovakis2010]
* [S. C. Kleene, *On Notation for Ordinal Numbers*, §2, p. 153][Kleene1938]
* Time-transfer formulation of Kleene's fixed-point theorem informed by Thomas Vidick,
  `https://github.com/vidick/MIPRE-formalization` (commit
  `5926bdff5db621f44682a101007ef2fe3ae8d970`, Apache-2.0; architectural/math reference only, no
  code copied).
* Direct `CslibFrontier` dependencies authored by Christian Reitwiessner (`Tactic/EncLen`),
  Clément Trecourt, and Edward Lockhart (`Halting/UnboundedSearch`) in
  `https://github.com/cslib-community/cslib-frontier` (Apache-2.0).
-/

public section

namespace Turing.MultiTapeTM.Universal

/-! ### Halting and exact step-count maps for `runWord` -/

/-- `runWord` eventually succeeds on `w` if and only if `d` halts on `w.map eBit`. -/
theorem exists_runWord_isSome_iff_halts {d : Desc} {w : List Bool} :
    (∃ t, (runWord d w t).isSome = true) ↔ d.Halts (w.map eBit) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨u, hu, -⟩ := runWord_eq_some_iff.mp ho
    exact ⟨t, congrArg Prod.snd hu⟩
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    unfold runWord universal
    simp [ht]

/-- Exact step-count map for `runWord` under `hardwire`. -/
theorem runWord_hardwire (d : Desc) (p x : List Bool) (t : ℕ) :
    runWord (hardwire d p) x (2 * (p.length + x.length) + 4 + t) = runWord d (p ++ x) t := by
  unfold runWord universal simulate
  dsimp only
  rw [Hardwire.iterate_hardwire]
  simp [Redirect.redirectCfg]

/-- Exact step-count map for `runWord` under `specialize`. -/
@[simp, scoped grind =]
theorem runWord_specialize (controller program : Desc) (x : List Bool) (t : ℕ) :
    runWord (specialize controller program) x (specializePrepareSteps program x + t) =
      runWord controller (delimit (eDesc program) ++ x) t := by
  unfold runWord
  rw [universal_specialize]

/-- Every polynomial-time bit-output function is realized by a universal description with an
explicit polynomial `runWord` clock. -/
theorem exists_desc_of_polyTime {α : Type} {enc : α ↪ List Bool} {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ∃ (d : Desc) (C K : ℕ),
      ∀ a, runWord d (enc a) (C * ((enc a).length + 1) ^ K) = some (f a) := by
  obtain ⟨C, K, k, State, _, tm, htm⟩ := computableInPolyTime_exists_timeAndSpace hf
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  exact ⟨desc eS eBit tm, C, K, fun a => runWord_desc_of_computesInTimeAndSpace eS (htm a)⟩

/-! ### Private parametric self-application plumbing -/

private def paramSelfDesc {α : Type} (G : Desc) (encP : α ↪ List Bool) (p : α) : Desc :=
  hardwire G (delimit (eDesc G) ++ delimit (encP p))

private theorem computableInPolyTime_paramSelfDesc_pair {α : Type} (encP : α ↪ List Bool) :
    ComputableInPolyTime (fun q : Desc × α => paramSelfDesc q.1 encP q.2)
      (encProd eDesc encP) eDesc := by
  have h1 : ComputableInPolyTime (fun q : Desc × α => eDesc q.1) (encProd eDesc encP) encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst eDesc encP)
  have h2 : ComputableInPolyTime (fun q : Desc × α => encP q.2) (encProd eDesc encP) encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.snd eDesc encP)
  exact computableInPolyTime_hardwire_comp (ComputableInPolyTime.fst eDesc encP) (by polytime)

private theorem descLen_paramSelfDesc_le {α : Type} (G : Desc) (encP : α ↪ List Bool) (p : α) :
    descLen (paramSelfDesc G encP p) ≤
      2500 * (4 * descLen G + 3) ^ 2 * ((encP p).length + 1) ^ 2 := by
  have hlen : (encProd eDesc encBits (G, delimit (eDesc G) ++ delimit (encP p))).length ≤
      (4 * descLen G + 3) * ((encP p).length + 1) := by
    simp only [length_encProd, List.length_append, length_delimit, descLen, encBits_apply]
    nlinarith
  exact (Hardwire.descLen_hardwire_le G _).trans
    ((Nat.mul_le_mul_left 2500 (Nat.pow_le_pow_left hlen 2)).trans_eq
      (by rw [Nat.mul_pow, Nat.mul_assoc]))

private theorem runWord_paramSelfDesc {α : Type} (G : Desc) (encP : α ↪ List Bool) (p : α)
    (x : List Bool) (t : ℕ) :
    runWord (paramSelfDesc G encP p) x
        (4 * descLen G + 4 * (encP p).length + 2 * x.length + 8 + t) =
      runWord G (encProd eDesc (encProd encP encBits) (G, (p, x))) t := by
  have hstep : 4 * descLen G + 4 * (encP p).length + 2 * x.length + 8 =
      2 * ((delimit (eDesc G) ++ delimit (encP p)).length + x.length) + 4 := by
    enc_len [descLen]
  rw [paramSelfDesc, hstep, runWord_hardwire]
  simp [encProd, List.append_assoc]

/-! ### Polynomial-time analogue of Kleene's second recursion theorem -/

private theorem kleene_param_time_bound (C_s D_s lenG t lp lx : ℕ) :
    4 * lenG + 4 * lp + 2 * lx + 8 +
      C_s * (t + (2 * lenG + 1 + (2 * lp + 1 + lx)) + 1) ^ D_s ≤
      (4 * lenG + 8 + C_s * (2 * lenG + 3) ^ D_s) * (t + lp + lx + 1) ^ max 1 D_s := by
  have hB : 1 ≤ t + lp + lx + 1 := Nat.succ_pos _
  have hlin : 4 * lenG + 4 * lp + 2 * lx + 8 ≤ (4 * lenG + 8) * (t + lp + lx + 1) := by nlinarith
  have hbase : t + (2 * lenG + 1 + (2 * lp + 1 + lx)) + 1 ≤
      (2 * lenG + 3) * (t + lp + lx + 1) := by nlinarith
  have h1 := hlin.trans (Nat.mul_le_mul_left _
    (by simpa only [pow_one] using Nat.pow_le_pow_right hB (le_max_left 1 D_s)))
  have h2 := ((Nat.mul_le_mul_left C_s (Nat.pow_le_pow_left hbase D_s)).trans_eq
    (by rw [Nat.mul_pow, Nat.mul_assoc])).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (le_max_right 1 D_s)))
  exact (Nat.add_le_add h1 h2).trans_eq (Nat.add_mul _ _ _).symm

/-- **Parametric polynomial-time analogue of Kleene's second recursion theorem**
(cf. [Sipser, 3rd ed., §6.1, Theorem 6.3, p. 248 and Theorem 6.8, p. 252][Sipser2013];
[Moschovakis, pp. 189-190][Moschovakis2010]; polynomial-time variant with step-count transfer):
for every polynomial-time description transformer `F : Desc × α → Desc`, there is a
polynomial-time family `e : α → Desc` with quadratic encoded description length whose `runWord`
behavior equals `F (e p, p)` and which transfers every `t`-step run of `F (e p, p)` to a run of
`e p` within `C * (t + (encP p).length + x.length + 1) ^ K` steps. -/
theorem exists_kleene_fixedPoint_param {α : Type} {encP : α ↪ List Bool}
    {F : Desc × α → Desc}
    (hF : ComputableInPolyTime F (encProd eDesc encP) eDesc) :
    ∃ (e : α → Desc) (C_len C K : ℕ),
      ComputableInPolyTime e encP eDesc ∧
      (∀ p, descLen (e p) ≤ C_len * ((encP p).length + 1) ^ 2) ∧
      (∀ p x o, (∃ t, runWord (e p) x t = some o) ↔ (∃ t, runWord (F (e p, p)) x t = some o)) ∧
      (∀ p x t o, runWord (F (e p, p)) x t = some o →
        runWord (e p) x (C * (t + (encP p).length + x.length + 1) ^ K) = some o) := by
  classical
  let encIn : Desc × (α × List Bool) ↪ List Bool := encProd eDesc (encProd encP encBits)
  let step : Desc × (α × List Bool) → ℕ → Option (List Bool) := fun q s =>
    runWord (F (paramSelfDesc q.1 encP q.2.1, q.2.1)) q.2.2 s
  have hstep : ComputableInPolyTime (fun r : (Desc × (α × List Bool)) × ℕ => step r.1 r.2)
      (encProd encIn encUnary) (encSilentOption encBits) := by
    have hself := (computableInPolyTime_paramSelfDesc_pair encP).comp
      (by polytime : ComputableInPolyTime
        (fun r : (Desc × (α × List Bool)) × ℕ => (r.1.1, r.1.2.1))
        (encProd encIn encUnary) (encProd eDesc encP))
    exact computableInPolyTime_runWord (hF.comp (hself.prod (by polytime)))
      (by polytime) (by polytime)
  obtain ⟨k, State, _, tm, C_s, D_s, hrun, hhalts⟩ := exists_unboundedSearch hstep
  have := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let G : Desc := desc eS eBit tm
  let e : α → Desc := paramSelfDesc G encP
  let C_t : ℕ := 4 * descLen G + 8 + C_s * (2 * descLen G + 3) ^ D_s
  have hfwd : ∀ p x t o, runWord (F (e p, p)) x t = some o →
      runWord (e p) x (C_t * (t + (encP p).length + x.length + 1) ^ max 1 D_s) = some o := by
    intro p x t o ho
    have hex : ∃ s, (step (G, (p, x)) s).isSome := ⟨t, by simp [step, e, ho]⟩
    let t₀ := Nat.find hex
    have ht₀_le : t₀ ≤ t := Nat.find_min' hex (by simp [step, e, ho])
    obtain ⟨o₀, ho₀⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
    have ho_eq : o₀ = o := runWord_eq_of_eq_some ho₀ ho
    subst ho_eq
    have hG := runWord_desc_of_computesInTimeAndSpace eS
      (hrun (G, (p, x)) t₀ o₀ (fun s hs => by simpa using Nat.find_min hex hs) ho₀)
    rw [← runWord_paramSelfDesc G encP p x] at hG
    refine runWord_mono ?_ hG
    have hlen : (encIn (G, (p, x))).length = 2 * descLen G + 1 + (2 * (encP p).length + 1 +
        x.length) := by simp [encIn, descLen]
    rw [hlen]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left C_s
      (Nat.pow_le_pow_left (by omega : t₀ + _ + 1 ≤ t + _ + 1) D_s)) _).trans
      (kleene_param_time_bound C_s D_s (descLen G) t (encP p).length x.length)
  refine ⟨e, 2500 * (4 * descLen G + 3) ^ 2, C_t, max 1 D_s,
    (computableInPolyTime_paramSelfDesc_pair encP).comp
      ((ComputableInPolyTime.const G).prod ComputableInPolyTime.id'),
    descLen_paramSelfDesc_le G encP, fun p x o => ?_, hfwd⟩
  refine ⟨fun ⟨t', ht'⟩ => ?_, fun ⟨t, ht⟩ => ⟨_, hfwd p x t o ht⟩⟩
  have hGH : G.Halts ((encIn (G, (p, x))).map eBit) := by
    have h1 := exists_runWord_isSome_iff_halts.mp ⟨t', Option.isSome_iff_exists.mpr ⟨o, ht'⟩⟩
    simpa only [e, paramSelfDesc, Desc.halts_hardwire, encIn, encProd_apply, encBits_apply,
      List.append_assoc] using h1
  obtain ⟨t, ht⟩ := (hhalts (G, (p, x))).mp ((Desc.halts_desc eS eBit tm _).mp hGH)
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.mp ht
  exact ⟨t, runWord_eq_of_eq_some ht' (hfwd p x t o' ho') ▸ ho'⟩

/-- **Polynomial-time analogue of Kleene's second recursion theorem**
(cf. [Sipser, 3rd ed., §6.1, Theorem 6.3, p. 248 and Theorem 6.8, p. 252][Sipser2013];
[Moschovakis, pp. 189-190][Moschovakis2010]; polynomial-time variant with step-count transfer):
for every polynomial-time `F : Desc → Desc`, there is a description `e` with the same `runWord`
behavior as `F e` and explicit polynomial step-count transfer. -/
theorem exists_kleene_fixedPoint {F : Desc → Desc} (hF : ComputableInPolyTime F eDesc eDesc) :
    ∃ (e : Desc) (C K : ℕ),
      (∀ x o, (∃ t, runWord e x t = some o) ↔ (∃ t, runWord (F e) x t = some o)) ∧
      (∀ x t o, runWord (F e) x t = some o →
        runWord e x (C * (t + x.length + 1) ^ K) = some o) := by
  obtain ⟨e, _, C, K, _, _, hbeh, htime⟩ :=
    exists_kleene_fixedPoint_param (encP := encUnit) (hF.comp (ComputableInPolyTime.fst _ _))
  refine ⟨e (), C, K, hbeh (), fun x t o ho => ?_⟩
  have hlen : (encUnit ()).length = 0 := rfl
  simpa only [hlen, add_zero] using htime () x t o ho

/-- **Direct self-referential polynomial-time machine:** for every polynomial-time
`body : Desc × α → List Bool`, there is a description `e : Desc` computing `a ↦ body (e, a)` in
time `C * ((encA a).length + 1) ^ K` directly via `specialize`, without universal search. -/
theorem exists_polyTime_selfRef {α : Type} {encA : α ↪ List Bool}
    {body : Desc × α → List Bool}
    (hbody : ComputableInPolyTime body (encProd eDesc encA) encBits) :
    ∃ (e : Desc) (C K : ℕ),
      ∀ a, runWord e (encA a) (C * ((encA a).length + 1) ^ K) = some (body (e, a)) := by
  have hg : ComputableInPolyTime (fun q : Desc × α => body (specialize q.1 q.1, q.2))
      (encProd eDesc encA) encBits := by
    have hdiag : ComputableInPolyTime (fun q : Desc × α => (q.1, q.1))
        (encProd eDesc encA) (encProd eDesc eDesc) := by polytime
    exact hbody.comp ((computableInPolyTime_specialize.comp hdiag).prod (by polytime))
  obtain ⟨G, C, K, hG⟩ := exists_desc_of_polyTime hg
  let e : Desc := specialize G G
  refine ⟨e, 4 * descLen G + 6 + C * (2 * descLen G + 2) ^ K, max 1 K, fun a => ?_⟩
  have hrun := hG (G, a)
  rw [encProd_apply, ← runWord_specialize G G (encA a)] at hrun
  refine runWord_mono ?_ hrun
  set B := (encA a).length + 1
  have hB : 1 ≤ B := Nat.succ_pos _
  have hprep : specializePrepareSteps G (encA a) ≤ (4 * descLen G + 6) * B ^ max 1 K := by
    have h1 : specializePrepareSteps G (encA a) ≤ (4 * descLen G + 6) * B := by
      simp only [specializePrepareSteps, B]
      nlinarith
    exact h1.trans (Nat.mul_le_mul_left _
      (by simpa only [pow_one] using Nat.pow_le_pow_right hB (le_max_left 1 K)))
  have hbodyT : C * ((encProd eDesc encA (G, a)).length + 1) ^ K ≤
      C * (2 * descLen G + 2) ^ K * B ^ max 1 K := by
    have hlen : (encProd eDesc encA (G, a)).length + 1 ≤ (2 * descLen G + 2) * B := by
      simp only [length_encProd, descLen, B]
      nlinarith
    calc C * ((encProd eDesc encA (G, a)).length + 1) ^ K
        ≤ C * ((2 * descLen G + 2) * B) ^ K := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hlen K)
      _ = C * (2 * descLen G + 2) ^ K * B ^ K := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ C * (2 * descLen G + 2) ^ K * B ^ max 1 K :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB (le_max_right 1 K))
  rw [Nat.add_mul]
  exact Nat.add_le_add hprep hbodyT

/-! ### Non-vacuity witnesses -/

-- A polynomial-time quine: a description outputting its own encoding `eDesc e` on every input.
private example :
    ∃ (e : Desc) (C K : ℕ),
      ∀ x : List Bool, runWord e x (C * (x.length + 1) ^ K) = some (eDesc e) := by
  have hbody : ComputableInPolyTime (fun q : Desc × List Bool => eDesc q.1)
      (encProd eDesc encBits) encBits :=
    ComputableInPolyTime.encoding_comp (ComputableInPolyTime.fst eDesc encBits)
  obtain ⟨e, C, K, h⟩ := exists_polyTime_selfRef hbody
  exact ⟨e, C, K, fun x => by simpa only [encBits_apply] using h x⟩

-- Non-vacuity of `exists_kleene_fixedPoint` on a constant `[true]` machine.
private example :
    ∃ (e : Desc) (Cd Kd C K : ℕ),
      ∀ x : List Bool,
        runWord e x (C * (Cd * (x.length + 1) ^ Kd + x.length + 1) ^ K) = some [true] := by
  obtain ⟨d, Cd, Kd, hd⟩ := exists_desc_of_polyTime (enc := encBits)
    (ComputableInPolyTime.const [true])
  obtain ⟨e, C, K, _, htime⟩ :=
    exists_kleene_fixedPoint (F := fun _ => d) (ComputableInPolyTime.const d)
  exact ⟨e, Cd, Kd, C, K, fun x => htime x (Cd * (x.length + 1) ^ Kd) [true] (hd x)⟩

end Turing.MultiTapeTM.Universal
