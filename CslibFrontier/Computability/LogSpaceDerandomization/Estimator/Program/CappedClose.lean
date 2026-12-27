/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.DescentRowSpec

/-!
# The final map of a line of the capped descent and its undo

The final map of a line with the terminal test (`closeSpec`) and its undo (`uncloseSpec`) either
fail, or put the cursor at one new place and answer `1`: the final map of the line (the
identity, or `childNat` for a copy line), filtered by the terminal test, and the cursor before
it. So both are a procedure that computes the code of the new cursor without changing the
registers, followed by a store of the cursor. This file gives that body (`cursorBody`) and proves
that the final map and its undo meet their specifications from a contract of the procedure that
computes the code.

## Main definitions

* `cursorBody`: compute the code of a new cursor, then store the cursor.
* `CloseCall`, `UncloseCall`: the contracts of the procedures that compute the code of the
  cursor after the final map and before it.

## Main results

* `cursorBody_triple`: the body moves the cursor to the place the code names.
* `close_holdsAt`, `unclose_holdsAt`: the final map and its undo meet their specifications.
-/

@[expose] public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram Turing.CounterProgram.WithCalls Turing.CounterProgram.WithCalls.Tour
open PositionDescent

/-! ### The store of a new cursor -/

/-- **The store of a new cursor**, with `m` arguments: call `cc` on the arguments `as` into the
register `m`; answer `0` for the code `0`, and otherwise store one less than the code in the
cursor register `cur` and answer `1`. -/
def cursorBody (m cc cur : ℕ) (as : List Expr) : Stmt :=
  .seq (.call m cc as) (.ite (.reg m) (.const 1) (.assign 0 (.const 0))
    (.seq (.store cur (.sub (.reg m) (.const 1))) (.assign 0 (.const 1))))

variable {Q : WithCalls} {w : List Bool} {W G s n : ℕ} {S : Spec}

/-- **The store of a new cursor moves the cursor to the place the code names**: if `cc` keeps the
registers and answers the code `o.elim 0 (· + 1)` of an optional cursor `o`, the body ends as a
move to `o` with the token `0`, in a layout `Rb'` that a store of the cursor `y` turns into the
layout at `y`. -/
theorem cursorBody_triple {m cc cur mc node : ℕ} {as : List Expr} {g r : List ℕ} {o : Option ℕ}
    {Rb' : List ℕ → ℕ → Prop} (hW : (m + 1) * (2 * s + 1) ≤ W)
    (hn : (m + 1) * (2 * s + 1) + 1 + mc ≤ n) (hr : Small (m + 1) s r)
    (hC : S.Call Q w W G cc g (as.map (·.eval r)) mc fun g' v =>
      g' = g ∧ v = o.elim 0 (· + 1) ∧ v < 2 ^ s)
    (hcur : ∀ y, o = some y → y < 2 ^ s → Rb' (write g cur y) y ∧ width (write g cur y) ≤ G)
    (hnc : node ≠ cur) :
    Q.Triple w W G n (· = (g, r)) (cursorBody m cc cur as) fun y =>
      Moved Rb' node g y.1 (y.2.getD 0 0) (o.map ((0, ·))) := by
  have hg := hC.width_le.1
  unfold cursorBody
  refine Triple.seq (mid := fun z => ∃ v, z = (g, write r m v) ∧ v = o.elim 0 (· + 1) ∧
      v < 2 ^ s)
    (Triple.call_of_call (i := m) hW hn rfl hC hr (by omega)
      fun g' v ⟨hg', hv, hvs⟩ _ => ⟨hvs, fun _ => ⟨v, by rw [hg'], hv, hvs⟩⟩)
    fun z ⟨v, hz, hv, hvs⟩ => ?_
  subst hz
  have hr₁ := hr.write (Nat.lt_succ_self m) hvs
  have hm : (Expr.reg m).eval (write r m v) = v := getD_write_self _ _ _
  cases o with
  | none =>
    obtain rfl : v = 0 := hv
    refine Triple.ite_of_lt (by simp [hm]) (Triple.assign_of_small (i := 0) (e := .const 0) hW hg
      hr₁ (by omega) (Nat.two_pow_pos s) fun _ => ?_) _ rfl
    exact ⟨rfl, getD_write_self _ _ _⟩
  | some y =>
    obtain rfl : v = y + 1 := hv
    obtain ⟨hRb, hgy⟩ := hcur y rfl (by omega)
    have he : (Expr.sub (.reg m) (.const 1)).eval (write r m (y + 1)) = y := by
      simp [Expr.eval_sub, hm]
    have hgy' : width (write g cur ((Expr.sub (.reg m) (.const 1)).eval (write r m (y + 1)))) ≤
        G := by
      rw [he]
      exact hgy
    refine Triple.ite_of_ge (by simp [hm]) (Triple.store_seq_of_small hW hg hgy' hr₁
      (Triple.assign_of_small (i := 0) (e := .const 1) hW hgy' hr₁ (by omega)
        (lt_of_le_of_lt (Nat.le_add_left 1 y) hvs)
        fun _ => ?_)) _ rfl
    rw [he]
    exact ⟨hRb, getD_write_ne hnc, getD_write_self _ _ _⟩

/-! ### The contracts of the codes of the cursor -/

section Contracts

variable (Q w W G s S) {ρ : Type} (D : PositionDescent ρ ℕ) (root : ρ) (Lb : ℕ → Prop)
  (Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop) (node B : ℕ)

/-- **The contract of the code of the final map** `cc`: at a legal arrived or finished node with
the record `r` in the layout `Rb`, `cc` on `[r.code, r.term]` keeps the global registers and
answers the code of the cursor after the final map of the line and the terminal test,
within the budget `m`. -/
def CloseCall (cc m : ℕ) : Prop :=
  ∀ g x k rs r, EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k) → D.Legal root Lb (x, k) →
    (k = .arrived rs r ∨ k = .done (r :: rs)) →
      S.Call Q w W G cc g [r.code, r.term] m fun g' v => g' = g ∧
        v = (((D.lineAt root rs r.code r.term).bind fun l => (l.post x).filter l.fits).elim 0
          (· + 1)) ∧ v < 2 ^ s

/-- **The contract of the code of the undone final map** `uc`: at a legal pop node in the layout
`Rb`, `uc` on `[ℓ, n, leaf]` keeps the global registers and answers the code of the
cursor before the final map (`uncloseAt`), within the budget `m`. -/
def UncloseCall (uc m : ℕ) : Prop :=
  ∀ g x rs ℓ n (leaf : Bool), EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, .pop rs ℓ n) →
    D.Legal root Lb (x, .pop rs ℓ n) →
      S.Call Q w W G uc g [ℓ, n, leaf.toNat] m fun g' v => g' = g ∧
        v = (D.uncloseAt root rs ℓ n leaf x).elim 0 (· + 1) ∧ v < 2 ^ s

end Contracts

/-! ### The final map and its undo -/

variable {ρ : Type} {D : PositionDescent ρ ℕ} {root : ρ} {Lb : ℕ → Prop}
  {Rb : (ℕ → ℕ) → List ℕ → ℕ → Prop} {node B cur cc mc q : ℕ} {nRow : List Record → ℕ → ℕ}

/-- **The final map of a line meets its specification**, by the store of the cursor whose code
`cc` computes (`CloseCall`), on arguments that fit the registers, in a layout `Rb` that
determines the cursor and that a store of the cursor `y` after the final map moves to `y`. -/
theorem close_holdsAt (hB : 7 ≤ B) (hcc : CloseCall Q w W G s S D root Lb Rb node B cc mc)
    (hx : ∀ f g x x', Rb f g x → Rb f g x' → x = x')
    (hcur : ∀ g x k rs r y, EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, k) →
      D.Legal root Lb (x, k) → (k = .arrived rs r ∨ k = .done (r :: rs)) →
      ((D.lineAt root rs r.code r.term).bind fun l => (l.post x).filter l.fits) = some y →
      y < 2 ^ s → Rb (g.getD · 0) (write g cur y) y ∧ width (write g cur y) ≤ G)
    (hnc : node ≠ cur)
    (hsm : ∀ x k rs r, D.Legal root Lb (x, k) → (k = .arrived rs r ∨ k = .done (r :: rs)) →
      r.code < 2 ^ s ∧ r.term < 2 ^ s)
    (hW : 3 * (2 * s + 1) ≤ W) (hn : ∀ rs ℓ, 3 * (2 * s + 1) + 1 + mc ≤ nRow rs ℓ)
    (hq : Q.body q = cursorBody 2 cc cur [.reg 0, .reg 1]) (g args : List ℕ) :
    (D.closeSpec root Lb Rb node B nRow).HoldsAt Q w W G q g args := by
  rintro ⟨x, k, hR, hz, rs, r, hk, rfl⟩
  obtain ⟨hℓ, he⟩ := hsm x k rs r hz hk
  have hC := hcc g x k rs r hR hz hk
  simp only [closeSpec, rowSpec, heldNode_eq hB hR.2, hq]
  refine Triple.mono ((cursorBody_triple hW (hn rs r.code) ⟨by simp, by simp [hℓ, he]⟩ hC
    (fun y => hcur g x k rs r y hR hz hk) hnc).conseq (fun _ h => h) fun y hy => ?_) ?_
  · rintro x' k' hR' - - rs' r' hk'
    obtain rfl := pk_injective hB (hR'.2.symm.trans hR.2)
    obtain ⟨rfl, rfl⟩ : rs' = rs ∧ r' = r := by
      rcases hk with rfl | rfl <;> rcases hk' with h | h <;> simp_all
    rwa [show x' = x from hx _ _ _ _ hR'.1 hR.1]
  · rcases hk with rfl | rfl <;> exact le_rfl

/-- **The undone final map meets its specification**, by the store of the cursor whose code `uc`
computes (`UncloseCall`), on arguments that fit the registers, in a layout `Rb` that determines
the cursor and that a store of the cursor `y` before the final map moves to `y`. -/
theorem unclose_holdsAt (hB : 7 ≤ B) (huc : UncloseCall Q w W G s S D root Lb Rb node B cc mc)
    (hx : ∀ f g x x', Rb f g x → Rb f g x' → x = x')
    (hcur : ∀ g x rs ℓ n (leaf : Bool) y,
      EdgeR (Rb (g.getD · 0)) node (D.pk root B) g (x, .pop rs ℓ n) →
      D.Legal root Lb (x, .pop rs ℓ n) → D.uncloseAt root rs ℓ n leaf x = some y → y < 2 ^ s →
      Rb (g.getD · 0) (write g cur y) y ∧ width (write g cur y) ≤ G)
    (hnc : node ≠ cur)
    (hsm : ∀ x rs ℓ n, D.Legal root Lb (x, .pop rs ℓ n) → ℓ < 2 ^ s ∧ n < 2 ^ s) (hs : 1 < 2 ^ s)
    (hW : 4 * (2 * s + 1) ≤ W) (hn : ∀ rs ℓ, 4 * (2 * s + 1) + 1 + mc ≤ nRow rs ℓ)
    (hq : Q.body q = cursorBody 3 cc cur [.reg 0, .reg 1, .reg 2]) (g args : List ℕ) :
    (D.uncloseSpec root Lb Rb node B nRow).HoldsAt Q w W G q g args := by
  rintro ⟨x, k, hR, hz, rs, ℓ, n, leaf, rfl, rfl⟩
  obtain ⟨hℓ, hn'⟩ := hsm x rs ℓ n hz
  have hC := huc g x rs ℓ n leaf hR hz
  simp only [uncloseSpec, rowSpec, heldNode_eq hB hR.2, hq]
  refine (cursorBody_triple hW (hn rs ℓ) ⟨by simp, ?_⟩ hC
    (fun y => hcur g x rs ℓ n leaf y hR hz) hnc).conseq (fun _ h => h) fun y hy => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro v (rfl | rfl | rfl)
    exacts [hℓ, hn', (Bool.toNat_le leaf).trans_lt hs]
  rintro x' k' hR' - - rs' ℓ' n' leaf' hk' hargs
  obtain rfl := pk_injective hB (hR'.2.symm.trans hR.2)
  obtain ⟨rfl, rfl, rfl⟩ : rs = rs' ∧ ℓ = ℓ' ∧ n = n' := by simpa using hk'
  obtain rfl : leaf = leaf' := by
    cases leaf <;> cases leaf' <;> simp_all
  rwa [show x' = x from hx _ _ _ _ hR'.1 hR.1]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
