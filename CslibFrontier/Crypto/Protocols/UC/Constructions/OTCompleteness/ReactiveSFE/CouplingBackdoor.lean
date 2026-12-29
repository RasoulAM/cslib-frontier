/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.ReactiveSFE.Coupling

/-!
# Pure Backdoor Step Preservation for Multi-Round Reactive SFE Coupling

Original library proof infrastructure (no cited external theorem; part of `#1212` and `#5285`)
proving the pure backdoor state-transition preservation lemmas for `ReactiveSFEInv` (abort,
zero-barrier and non-zero-barrier `AuthGMWBackQ.deliverWire`, and flipping
`AuthGMWBackQ.deliverOpen`), consumed by `ReactiveSFE.SimStep`.

All results hold for every `n : ℕ` (including `n = 0`) and arbitrary (possibly non-uniform)
transition-circuit families; no equivalence with ITM UC [Canetti2020] is claimed. All public
declarations in this module are theorems.

## Main results

* `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.onAbort`: abort preservation when the corruption set is
  nonempty.
* `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.onDeliverWire_flush`,
  `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.onDeliverWire_noFlush`: wire-delivery preservation on
  zero-barrier flips (with flushed corrupted inputs) and on all other wires.
* `Cslib.Crypto.Protocols.UC.ReactiveSFEInv.onDeliverOpen_flip`: opening-flip preservation and
  ideal prefix-submission / non-abort discharge.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC framework context.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits

private theorem zb_lt_stride {n wState wIn wOut : ℕ}
    (C : Circuit Boolean.signature (wState + n * wIn) (wState + n * wOut)) :
    gmwZeroBarrier 1 (wState + n * wIn) < reactiveSFECodeStride n wState wIn C.code := by
  simp only [reactiveSFECodeStride_eq C, gmwZeroBarrier, Nat.one_mul]
  omega

namespace ReactiveSFEInv

section Steps

variable {n : ℕ} {cfg : ReactiveSFEParams} {C : ReactiveSFECircuitFamily n cfg}
  {κ : ℕ} {Cset : Finset (Fin n)}

/-- Setting `aborted := true` when `Cset.Nonempty` preserves `ReactiveSFEInv`. -/
theorem onAbort {st aR sS sfe} (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe)
    (hCne : Cset.Nonempty) :
    ReactiveSFEInv cfg C κ Cset st (aR.onBackdoor .abort).2
      { sS with aborted := true } { sfe with aborted := true } := by
  rw [AuthGMWState.onBackdoor_abort_of_canAbort (hI.canAbort_eq.trans (decide_eq_true hCne))]
  have hs := hI.sm
  rw [DenseAuthState.toAuthState_toBoundedAuthState_of_valid hI.sS_valid] at hs
  exact { hI with
    sS_valid := hI.sS_valid.with_aborted true
    sfe_valid := ⟨hI.sfe_valid.secParam_eq, hI.sfe_valid.canAbort_eq, hI.sfe_valid.inputs_length⟩
    aborted_eq := rfl
    wire_deps := ⟨hI.wire_deps.spec⟩
    sm := by
      rw [DenseAuthState.toAuthState_toBoundedAuthState_of_valid (hI.sS_valid.with_aborted true)]
      exact { hs with aborted_eq := rfl } }

private theorem deliverWire_flip_core {st aR sS sfe} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe) {w : ℕ}
    (hw : w < reactiveSFECap n cfg C κ) {op : AuthGMWWireOp n}
    (hflip : (aR.wires w).isNone = true ∧
      ((aR.onBackdoor (.deliverWire w op)).2.wires w).isSome = true) :
    let stride := reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let r := w / stride
    ∃ v, (aR.onBackdoor (.deliverWire w op)).2 =
        { aR with wires := fun u => if u = w then some v else aR.wires u } ∧
      (∀ h ∉ Cset, (sfe.inputs.lookup (r, h)).isSome = true) ∧
      ReactiveWireDeps (C κ) { aR with wires := fun u => if u = w then some v else aR.wires u } ∧
      (∀ xs : ℕ → Fin n → List Bool, (∀ t i, (xs t i).length = cfg.wIn κ) →
        (∀ t (i : Fin n) k, k < cfg.wIn κ → ∀ b,
          aR.inputVal (t * stride + cfg.wState κ + i.val * cfg.wIn κ + k) i = some b →
          (xs t i).getD k false = b) →
        ∀ u b, (if u = w then some v else aR.wires u) = some b →
          b = reactiveSFEExpectedVal (C κ) xs u) ∧
      (∀ u p, aR.opened u p = true → u < reactiveSFECap n cfg C κ ∧
        (if u = w then some v else aR.wires u).isSome = true ∧
        u ∈ reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code (u / stride) p) := by
  intro stride r
  have hr : r < cfg.maxRounds κ :=
    (Nat.div_lt_iff_lt_mul (reactiveSFECodeStride_pos _ _ _ _)).mpr hw
  have hok : (∀ j, aR.wireCmd w j = some op) ∧ ∃ v, aR.evalWireOp w op = some v ∧
      (aR.onBackdoor (.deliverWire w op)).2 =
        { aR with wires := fun u => if u = w then some v else aR.wires u } := by
    have hf2 := hflip.2
    dsimp only [AuthGMWState.onBackdoor] at hf2 ⊢
    split_ifs at hf2 ⊢ with hg
    · cases hev : aR.evalWireOp w op with
      | none => simp [hev, Option.isNone_iff_eq_none.mp hflip.1] at hf2
      | some v =>
        obtain ⟨_, _, _, _, hall⟩ := hg
        exact ⟨hall, v, rfl, rfl⟩
    · simp [Option.isNone_iff_eq_none.mp hflip.1] at hf2
  obtain ⟨hall, v, hev, haR'⟩ := hok
  have hhon : ∀ h ∉ Cset, (sfe.inputs.lookup (r, h)).isSome = true ∧
      (w, op) ∈ reactiveSFERoundWireSpec n (cfg.wState κ) (cfg.wIn κ) (C κ).code r := fun h hh => by
    have hc := (hI.honest_cmd w hw h hh).symm.trans (hall h)
    split_ifs at hc with hst
    · exact ⟨(hI.honest_sub r hr h hh).symm.trans hst, reactiveSFERoundSpecOp_eq_some_iff.mp hc⟩
  obtain ⟨h₀, hh₀⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hne)
  have hspec := (hhon h₀ hh₀).2
  refine ⟨v, haR', fun h hh => (hhon h hh).1, ⟨fun u hu => ?_⟩, fun xs hxl hxi u b hb => ?_,
    fun u p h => let ⟨h1, h2, h3⟩ := hI.opened_spec u p h
      ⟨h1, by by_cases huw : u = w <;> simp [huw, h2], h3⟩⟩
  · dsimp only at hu ⊢
    by_cases huw : u = w
    · subst huw
      have hd := (aR.evalWireOp_isSome_iff_deps u op).mp (by simp [hev])
      refine ⟨op, hspec, fun d hdm => ?_, fun o ho => by simpa [ho] using hd⟩
      cases op with
      | input _ => cases hdm
      | gate _ => by_cases hdu : d = u <;> simp [hdu, hd d hdm]
    · obtain ⟨op', h2, h3, h4⟩ := hI.wire_deps.spec u (by simpa [huw] using hu)
      exact ⟨op', h2, fun d hdm => by by_cases hdw : d = w <;> simp [hdw, h3 d hdm], h4⟩
  · by_cases huw : u = w
    · subst huw
      simp only [↓reduceIte, Option.some.injEq] at hb
      exact hb ▸ evalWireOp_eq_reactiveSFEExpectedVal (fun t _ => hxl t) (hxi _)
        (hI.wires_val xs hxl hxi) hspec hev
    · exact hI.wires_val xs hxl hxi u b (by simpa [huw] using hb)

/-- Flipping round `r`'s zero barrier via `deliverWire` and flushing extracted corrupted inputs into
`sfe'` preserves `ReactiveSFEInv` whenever `Cset ≠ Finset.univ`. -/
theorem onDeliverWire_flush {st aR sS s₁ s₂ sfe sfe'} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe) {w : ℕ}
    (hw : w < reactiveSFECap n cfg C κ) {op : AuthGMWWireOp n}
    (hflip : (aR.wires w).isNone = true ∧
      ((aR.onBackdoor (.deliverWire w op)).2.wires w).isSome = true)
    (hmod : w % reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code =
      gmwZeroBarrier 1 (cfg.wState κ + n * cfg.wIn κ))
    (hv₁ : s₁.Valid (reactiveSFECap n cfg C κ))
    (hsm₁ : ReactiveSFESimMatch Cset aR
      (s₁.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState)
    (hv₂ : s₂.Valid (reactiveSFECap n cfg C κ))
    (hsm₂ : ReactiveSFESimMatch Cset (aR.onBackdoor (.deliverWire w op)).2
      (s₂.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState)
    (hvt : sfe'.Valid cfg κ Cset) (hdel : sfe'.delivered = sfe.delivered)
    (hab : sfe'.aborted = sfe.aborted)
    (hlk : ∀ r' j, sfe'.inputs.lookup (r', j) =
      if r' = w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code ∧
          j ∈ Cset ∧ sfe.inputs.lookup
            (w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code, j) = none then
        some (reactiveSFEExtractInput (cfg.wState κ) (cfg.wIn κ) (C κ).code s₁
          (w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code) j)
      else sfe.inputs.lookup (r', j)) :
    ReactiveSFEInv cfg C κ Cset st (aR.onBackdoor (.deliverWire w op)).2 s₂ sfe' := by
  let stride := reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
  let r := w / stride
  let zb := gmwZeroBarrier 1 (cfg.wState κ + n * cfg.wIn κ)
  obtain ⟨v, haR', hhon, hdeps', hval', hop'⟩ := hI.deliverWire_flip_core hne hw hflip
  have hzb_lt : zb < stride := zb_lt_stride (C κ)
  have hweq : r * stride + zb = w := by
    have hdm := Nat.div_add_mod w stride
    rwa [Nat.mul_comm, show w % stride = zb from hmod] at hdm
  have hallIn := (hdeps'.of_zeroBarrier r (by
    change (if r * stride + zb = w then some v else _).isSome = true
    rw [ite_eq_left hweq]
    rfl)).1
  have hlk_mono : ∀ r' j, (sfe.inputs.lookup (r', j)).isSome = true →
      (sfe'.inputs.lookup (r', j)).isSome = true := fun r' j hj => by
    rw [hlk]
    split_ifs <;> simp [hj]
  rw [haR'] at hsm₂ ⊢
  exact { hI with
    sS_valid := hv₂
    sfe_valid := hvt
    aborted_eq := hI.aborted_eq.trans hab.symm
    sm := hsm₂
    honest_sub := fun r' hr' h hh => by
      simp only [hlk, hh, false_and, and_false, ↓reduceIte, hI.honest_sub r' hr' h hh]
    honest_in := fun u hu h hh => by simp [hlk, hh, hI.honest_in u hu h hh]
    corrupt_in := fun r' hr' c hc v' hv' k hk => by
      rw [hlk] at hv'
      split_ifs at hv' with hcond
      · rcases hcond with ⟨rfl, _, _⟩
        obtain rfl := Option.some.inj hv'
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hallIn c k hk)
        have hs1 := hsm₁.in_corrupt (r * stride + cfg.wState κ + c.val * cfg.wIn κ + k) c hc
        rw [DenseAuthState.toAuthState_toBoundedAuthState_of_valid hv₁] at hs1
        dsimp only at hs1 hb ⊢
        simp only [reactiveSFEExtractInput, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hk, Option.map_some, Option.getD_some, Array.getD_eq_getD_getElem?,
          List.getElem?_toArray]
        rw [← List.getD_eq_getElem?_getD]
        change aR.inputVal (r * stride + cfg.wState κ + c.val * cfg.wIn κ + k) c =
          some ((s₁.inputVal.getD (r * stride + cfg.wState κ + c.val * cfg.wIn κ + k)
            (fun _ => none) c).getD false)
        rw [← hs1, hb, Option.getD_some]
      · exact hI.corrupt_in r' hr' c hc v' hv' k hk
    wire_deps := hdeps'
    wires_val := hval'
    zb_flushed := fun r' hr' hzb' j => by
      dsimp only at hzb'
      by_cases he : r' * stride + zb = w
      · have hrr : r' = r := (div_mod_stride (r := r') hzb_lt).1.symm.trans (by rw [he])
        rw [hrr]
        by_cases hj : j ∈ Cset
        · rw [hlk]
          cases sfe.inputs.lookup (r, j) <;> simp [r, stride, hj]
        · exact hlk_mono r j (hhon j hj)
      · exact hlk_mono r' j (hI.zb_flushed r' hr' (by simpa [stride, zb, he] using hzb') j)
    opened_spec := hop'
    del_prefix := fun r' j h => (sfe'.prefixSubmitted_eq_true r').mpr fun t ht k =>
      hlk_mono t k ((sfe.prefixSubmitted_eq_true r').mp (hI.del_prefix r' j (hdel ▸ h)) t ht k)
    del_honest := fun r' hr' h hh => hdel.symm ▸ hI.del_honest r' hr' h hh
    del_corrupt := fun u c hc h => hdel.symm ▸ hI.del_corrupt u c hc h }

/-- Flipping any non-zero-barrier wire via `deliverWire` preserves `ReactiveSFEInv` with `sfe`
unchanged whenever `Cset ≠ Finset.univ`. -/
theorem onDeliverWire_noFlush {st aR sS s₂ sfe} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe) {w : ℕ}
    (hw : w < reactiveSFECap n cfg C κ) {op : AuthGMWWireOp n}
    (hflip : (aR.wires w).isNone = true ∧
      ((aR.onBackdoor (.deliverWire w op)).2.wires w).isSome = true)
    (hmod : w % reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code ≠
      gmwZeroBarrier 1 (cfg.wState κ + n * cfg.wIn κ))
    (hv₂ : s₂.Valid (reactiveSFECap n cfg C κ))
    (hsm₂ : ReactiveSFESimMatch Cset (aR.onBackdoor (.deliverWire w op)).2
      (s₂.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState) :
    ReactiveSFEInv cfg C κ Cset st (aR.onBackdoor (.deliverWire w op)).2 s₂ sfe := by
  let stride := reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
  let zb := gmwZeroBarrier 1 (cfg.wState κ + n * cfg.wIn κ)
  obtain ⟨_, haR', _, hdeps', hval', hop'⟩ := hI.deliverWire_flip_core hne hw hflip
  have hzb_lt : zb < stride := zb_lt_stride (C κ)
  rw [haR'] at hsm₂ ⊢
  exact { hI with
    sS_valid := hv₂
    sm := hsm₂
    wire_deps := hdeps'
    wires_val := hval'
    zb_flushed := fun r' hr' hzb' => by
      have hne' : r' * stride + zb ≠ w := fun he =>
        hmod (he ▸ (div_mod_stride (r := r') hzb_lt).2)
      exact hI.zb_flushed r' hr' (by simpa [stride, zb, hne'] using hzb')
    opened_spec := hop' }

/-- When `deliverOpen w p` flips `opened w p` from `false` to `true` (with `Cset ≠ Finset.univ`),
`sfe` is non-aborted, `sfe.prefixSubmitted r = true`, and delivering `(r, p)` iff `p ∈ Cset` or all
of `p`'s round-`r` open wires are now opened preserves `ReactiveSFEInv`. -/
theorem onDeliverOpen_flip {st aR sS s₂ sfe} (hne : Cset ≠ Finset.univ)
    (hI : ReactiveSFEInv cfg C κ Cset st aR sS sfe) {w : ℕ}
    (hw : w < reactiveSFECap n cfg C κ) (p : Fin n)
    (hflip : ((aR.onBackdoor (.deliverOpen w p)).2.opened w p && !aR.opened w p) = true)
    (hv₂ : s₂.Valid (reactiveSFECap n cfg C κ))
    (hsm₂ : ReactiveSFESimMatch Cset (aR.onBackdoor (.deliverOpen w p)).2
      (s₂.toBoundedAuthState (reactiveSFECap n cfg C κ)).toAuthState) :
    let r := w / reactiveSFECodeStride n (cfg.wState κ) (cfg.wIn κ) (C κ).code
    let send := decide (p ∈ Cset) ||
      (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r p).all fun u =>
        (aR.onBackdoor (.deliverOpen w p)).2.opened u p
    (!sfe.aborted) = true ∧ sfe.prefixSubmitted r = true ∧
      ReactiveSFEInv cfg C κ Cset st (aR.onBackdoor (.deliverOpen w p)).2 s₂
        (if send then { sfe with delivered := (r, p) :: sfe.delivered } else sfe) := by
  intro r send
  have hr : r < cfg.maxRounds κ :=
    (Nat.div_lt_iff_lt_mul (reactiveSFECodeStride_pos _ _ _ _)).mpr hw
  obtain ⟨⟨_, hnab, hdef, hvall⟩, haR'⟩ := aR.onBackdoor_deliverOpen_of_flip w p hflip
  have hold : aR.opened w p = false := by simpa using ((Bool.and_eq_true _ _).mp hflip).2
  obtain ⟨h₀, hh₀⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr hne)
  have hwmem : w ∈ reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r p := by
    have := (Bool.and_eq_true _ _).mp ((hI.honest_ov w hw p h₀ hh₀).symm.trans (hvall h₀))
    simpa [List.contains_iff_mem] using this.2
  have hpre : sfe.prefixSubmitted r = true := (sfe.prefixSubmitted_eq_true r).mpr fun t ht =>
    hI.zb_flushed t (Nat.lt_of_le_of_lt ht hr)
      ((hI.wire_deps.of_zeroBarrier r (hI.wire_deps.zeroBarrier_of_openWire hwmem hdef)).2 t ht)
  have hsend_def : send = (decide (p ∈ Cset) ||
      (reactiveSFERoundOpenWires n (cfg.wState κ) (cfg.wIn κ) (C κ).code r p).all fun u =>
        if u = w ∧ p = p then true else aR.opened u p) := by simp only [send, haR']
  have hdel_iff (r' : ℕ) (j : Fin n) :
      (if send then (r, p) :: sfe.delivered else sfe.delivered).contains (r', j) = true ↔
        (send = true ∧ r' = r ∧ j = p) ∨ sfe.delivered.contains (r', j) = true := by
    cases send <;> simp only [↓reduceIte, Bool.false_eq_true, false_and, false_or, true_and,
      List.contains_cons, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq]
  refine ⟨hI.aborted_eq ▸ hnab, hpre, ?_⟩
  rw [show (if send then { sfe with delivered := (r, p) :: sfe.delivered } else sfe) =
    { sfe with delivered := if send then (r, p) :: sfe.delivered else sfe.delivered } from by
      cases send <;> rfl]
  rw [haR'] at hsm₂ ⊢
  exact { hI with
    sS_valid := hv₂
    sfe_valid := ⟨hI.sfe_valid.secParam_eq, hI.sfe_valid.canAbort_eq, hI.sfe_valid.inputs_length⟩
    sm := hsm₂
    wire_deps := ⟨hI.wire_deps.spec⟩
    opened_spec := fun u p' h => by
      by_cases he : u = w ∧ p' = p
      · rcases he with ⟨rfl, rfl⟩
        exact ⟨hw, hdef, hwmem⟩
      · exact hI.opened_spec u p' (by simpa only [he, ↓reduceIte] using h)
    del_prefix := fun r' j h =>
      ((hdel_iff r' j).mp h).elim (fun ⟨_, he, _⟩ => he ▸ hpre) (hI.del_prefix r' j)
    del_honest := fun r' hr' h hh => by
      rw [hdel_iff]
      by_cases hhp : h = p
      · subst hhp
        by_cases hrr : r' = r
        · subst hrr
          have hnd : sfe.delivered.contains (r, h) = false := Bool.eq_false_iff.mpr fun hd => by
            simpa [hold] using (hI.del_honest r hr h hh).mp hd w hwmem
          simp only [and_true, hnd, Bool.false_eq_true, or_false, hsend_def, decide_eq_false hh,
            Bool.false_or, List.all_eq_true]
        · simp only [hrr, false_and, and_false, false_or, hI.del_honest r' hr' h hh]
          exact forall₂_congr fun u hu => by
            have hne' : u ≠ w := fun he => hrr ((Nat.div_eq_of_lt_le
              (reactiveSFERoundOpenWires_bounds _ r' h hu).1
              (reactiveSFERoundOpenWires_bounds _ r' h hu).2).symm.trans (by rw [he]))
            simp only [hne', false_and, ↓reduceIte]
      · simp only [hhp, and_false, false_or, ↓reduceIte, hI.del_honest r' hr' h hh]
    del_corrupt := fun u c hc h => (hdel_iff _ c).mpr <| by
      by_cases he : u = w ∧ c = p
      · rcases he with ⟨rfl, rfl⟩
        exact .inl ⟨by simp only [hsend_def, decide_eq_true hc, Bool.true_or], rfl, rfl⟩
      · exact .inr (hI.del_corrupt u c hc (by simpa only [he, ↓reduceIte] using h)) }

end Steps

end ReactiveSFEInv

end Cslib.Crypto.Protocols.UC

end
