/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
public import CslibFrontier.Logics.Propositional.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoringLowerBound
import CslibFrontier.Logics.Propositional.CuttingPlanes.ProtocolInterpolation
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.Resolution

/-!
# Cutting planes with communicated auxiliary wires

The left and right systems have private variables and common graph bits.
The sides can also identify pairs of private wires. We charge a protocol for
producing consistent link values on a clique input and a colorable input.
The protocol need only permit separate completions on the two sides.
All proof lines may use arbitrary variables, including both sets of private wires.

* `LinkedSystem` identifies designated pairs by two linear inequalities.
* `linked_separator` compiles a proof and a link-completing protocol into one
  integer monotone separator, losing a factor two per communicated bit.
* `clique_helpers_separator` applies this to private Boolean helper families
  with one-way sharing.
* `clique_helpers_refutable` verifies existence of refutations with these helpers.

This is an original use of unit-shared interpolation. `LinkedCliqueCollision`
turns the separator into a lifted collision search.
-/

namespace Cslib.Logic.PL.CuttingPlanes

open Cslib Cslib.Communication Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique
noncomputable section

variable {m s : ℕ} {Y Z W : Type}

private def pin {U : Type} (u : U) (d b : Bool) : Ineq (Fin m ⊕ U) :=
  let a : ℤ := if d then 1 else -1
  ⟨Finsupp.single (.inr u) a, a * b.toInt⟩

private def join (A : Set (Ineq (Fin m ⊕ Y))) (B : Set (Ineq (Fin m ⊕ Z))) :=
  Ineq.relabel (Sum.map id Sum.inl) '' A ∪ Ineq.relabel (Sum.map id Sum.inr) '' B

private def link (u : Y) (v : Z) (d b : Bool) : Ineq (Fin m ⊕ (Y ⊕ Z)) :=
  (pin u d b).relabel (Sum.map id Sum.inl) + (pin v (!d) b).relabel (Sum.map id Sum.inr)

/-- Common graph variables and copies of the private wires in a and b.
The two link inequalities say that each pair has equal values. -/
@[expose] public def LinkedSystem (A : Set (Ineq (Fin m ⊕ Y))) (B : Set (Ineq (Fin m ⊕ Z)))
    (a : W → Y) (b : W → Z) : Set (Ineq (Fin m ⊕ (Y ⊕ Z))) :=
  Ineq.relabel (Sum.map id Sum.inl) '' A ∪ Ineq.relabel (Sum.map id Sum.inr) '' B ∪
    {L | ∃ i, ∃ d : Bool, L =
      (⟨Finsupp.single (.inr (.inl (a i))) (if d then 1 else -1), 0⟩ : Ineq _) +
      ⟨Finsupp.single (.inr (.inr (b i))) (if d then -1 else 1), 0⟩}

variable {A : Set (Ineq (Fin m ⊕ Y))} {B : Set (Ineq (Fin m ⊕ Z))}
    {a : W → Y} {b : W → Z}

private def fixed (A : Set (Ineq (Fin m ⊕ Y))) (a : W → Y) (w : W → Bool) :=
  A ∪ {L | ∃ i d, L = pin (a i) d (w i)}

private theorem fixed_models (w : W → Bool) (x : Fin m → Bool) (q : Y → Bool)
    (sat : ∀ L ∈ A, L.Holds (Sum.elim x q)) (agree : ∀ i, q (a i) = w i) :
    ∀ L ∈ fixed A a w, L.Holds (Sum.elim x q) := by
  rintro L (old | ⟨i, d, rfl⟩)
  · exact sat _ old
  · simp [Ineq.Holds, pin, agree]

private theorem simulate_hyp {U : Type} {Γ Δ : Set (Ineq U)}
    (h : RefutableInSize Γ s) (hyp : ∀ L ∈ Γ, DerivableInSize Δ L 3) :
    RefutableInSize Δ (3 * s) := by
  obtain ⟨ls, pr, one, len⟩ := h
  have lp := isProof_iff_lineProof.mp pr
  obtain ⟨out, growth, keep⟩ := LineProof.Grows.simulate id 3 lp
    (LineProof.nil : LineProof (rules U) Δ []) (by
      intro _ p L hl _
      obtain ⟨u, proof, mem, cost⟩ := hyp L hl
      obtain ⟨_, g, used⟩ := LineProof.Grows.comp (isProof_iff_lineProof.mp proof) p
        (fun _ h => .inl h)
      exact ⟨_, g.mono cost, used _ mem⟩) (by
      intro _ p r hr _ prev
      exact ⟨_, (LineProof.Grows.step p hr (fun i hi => (prev i hi).2)).mono (by decide),
        List.mem_cons_self⟩)
  exact ⟨out, isProof_iff_lineProof.mpr growth.lineProof, keep _ one,
    growth.length_of_nil.trans (Nat.mul_le_mul_left _ len)⟩

private theorem fixed_proof (h : RefutableInSize (LinkedSystem A B a b) s) (w : W → Bool) :
    RefutableInSize (join (fixed A a w) (fixed B b w)) (3 * s) := by
  apply simulate_hyp h
  rintro L ((⟨E, hE, rfl⟩ | ⟨F, hF, rfl⟩) | ⟨i, d, rfl⟩)
  · refine (DerivableInSize.hyp ?_).mono (by decide)
    exact .inl ⟨E, .inl hE, rfl⟩
  · refine (DerivableInSize.hyp ?_).mono (by decide)
    exact .inr ⟨F, .inl hF, rfl⟩
  have both : DerivableInSize (join (fixed A a w) (fixed B b w))
      (link (a i) (b i) d (w i)) 3 := by
    unfold link
    refine (DerivableInSize.hyp ?_).add (.hyp ?_)
    · exact .inl ⟨_, .inr ⟨i, d, rfl⟩, rfl⟩
    · exact .inr ⟨_, .inr ⟨i, !d, rfl⟩, rfl⟩
  convert both using 1
  apply Ineq.ext
  · cases d <;> simp [link, pin, Ineq.coeff_relabel, -Finsupp.single_neg]
  · cases d <;> simp [link, pin]


/-- On each pair of input graphs the communicated bits admit independent
left and right completions. No single graph need satisfy both systems. -/
@[expose] public def CompletesLinks (A : Set (Ineq (Fin m ⊕ Y))) (B : Set (Ineq (Fin m ⊕ Z)))
    (a : W → Y) (b : W → Z) (x y : Fin m → Bool) (w : W → Bool) :=
  (∃ q, (∀ L ∈ A, L.Holds (Sum.elim x q)) ∧ ∀ i, q (a i) = w i) ∧
  (∃ r, (∀ L ∈ B, L.Holds (Sum.elim y r)) ∧ ∀ i, r (b i) = w i)

private theorem separate_links (h : RefutableInSize (LinkedSystem A B a b) s)
    (pos : ∀ L ∈ A, ∀ i, 0 ≤ L.coeff (.inl i))
    (unit : ∀ L ∈ A, ∀ i j, L.coeff (.inl i) ≠ 0 → L.coeff (.inl j) ≠ 0 → i = j)
    (w : W → Bool) :
    ∃ D : MonRealDAG m ℤ, D.size ≤ 3 * s ∧
      ∀ x y, CompletesLinks A B a b x y w → 0 ≤ D.eval x ∧ D.eval y < 0 := by
  obtain ⟨ls, pr, contra, len⟩ := fixed_proof h w
  have zero (u : Y) d c (i : Fin m) : (pin u d c).coeff (.inl i) = 0 := by
    classical
    simp [pin]
  obtain ⟨D, size, left, right⟩ := pr.exists_monRealDAG_int_of_unitShared contra (by
    rintro L (old | ⟨i, d, rfl⟩) j
    · exact pos L old j
    · rw [zero]) (by
    rintro L (old | ⟨i, d, rfl⟩) j k hj hk
    · exact unit L old j k hj hk
    · exact (hj (zero _ _ _ _)).elim)
  refine ⟨D, size.trans len, ?_⟩
  rintro x y ⟨⟨q, hq, eq⟩, ⟨r, hr, er⟩⟩
  exact ⟨left x q (fixed_models w x q hq eq),
    lt_of_not_ge (right y r (fixed_models w y r hr er))⟩

open Cslib.BitString.Graph

/-- Compile a protocol that completes link values to one integer monotone
separator. The clique and coloring parameters need not follow a schedule. -/
public theorem linked_separator {n k c s : ℕ}
    {A : Set (Ineq (Fin (edgeCount n) ⊕ Y))}
    {B : Set (Ineq (Fin (edgeCount n) ⊕ Z))}
    (pos : ∀ L ∈ A, ∀ i, 0 ≤ L.coeff (.inl i))
    (unit : ∀ L ∈ A, ∀ i j, L.coeff (.inl i) ≠ 0 → L.coeff (.inl j) ≠ 0 → i = j)
    (p : Protocol (BitString (edgeCount n)) (BitString (edgeCount n)) (W → Bool))
    (run : ∀ x, clique n k x = true →
      ∀ y, (graph y).Colorable c → CompletesLinks A B a b x y (p.run x y))
    (h : RefutableInSize (LinkedSystem A B a b) s) :
    ∃ D : MonRealDAG (edgeCount n) ℤ, D.size + 1 ≤ 2 ^ p.depth * (3 * s + 1) ∧
      (∀ x, clique n k x = true → 0 ≤ D.eval x) ∧
      ∀ y, (graph y).Colorable c → D.eval y < 0 := by
  obtain ⟨D, size, left, right⟩ := separator_of_protocol (s := 3 * s) p
    {x | clique n k x = true} {y | (graph y).Colorable c} (by
      intro w
      obtain ⟨D, cost, ok⟩ := separate_links h pos unit w
      exact ⟨D, cost, fun x hx y hy eq => ok x y (eq ▸ run x hx y hy)⟩)
  exact ⟨D, size.trans (Nat.mul_le_mul_right _ p.leafCount_le_two_pow_depth), left, right⟩

/-- Extend the clique witnesses by any family of Boolean functions. The
additional inequalities may be any valid consequences of these definitions
on the private bits. They cannot mention the common graph bits. -/
@[expose] public def cliqueWithHelpers {n k : ℕ} (f : (Fin k × Fin n → Bool) → Y → Bool) :
    Set (Ineq (Fin (edgeCount n) ⊕ ((Fin k × Fin n) ⊕ Y))) :=
  Ineq.relabel (Sum.map id Sum.inl) '' (CNF.clique n k).toIneqs ∪
    Ineq.relabel Sum.inr '' {L | ∀ q, L.Holds (Sum.elim q (f q))}

/-- Extend coloring witnesses by arbitrary functions of the graph, coloring
witness and communicated bits. Every consequence valid for all such inputs is
allowed. This includes the defining clauses of AND and XOR gates. -/
@[expose] public def coloringWithHelpers {n r g : ℕ}
    (f : BitString (edgeCount n) → (Fin n × Fin r → Bool) → BitString g → Z → Bool) :
    Set (Ineq (Fin (edgeCount n) ⊕ ((Fin n × Fin r) ⊕ (Fin g ⊕ Z)))) :=
  Ineq.relabel (Sum.map id Sum.inl) '' (CNF.coloring n r).toIneqs ∪
    {L | ∀ x q w, L.Holds (Sum.elim x (Sum.elim q (Sum.elim w (f x q w))))}

/-- Every choice of helpers admits a refutation, by relabeling the original
clique-coloring refutation and ignoring the extra assumptions. -/
public theorem clique_helpers_refutable {n k r g : ℕ} (hr : r < k)
    (f : (Fin k × Fin n → Bool) → Y → Bool) (a : Fin g → ((Fin k × Fin n) ⊕ Y))
    (h : BitString (edgeCount n) → (Fin n × Fin r → Bool) → BitString g → Z → Bool) :
    ∃ s, RefutableInSize (LinkedSystem (cliqueWithHelpers f) (coloringWithHelpers h)
      a (Sum.inr ∘ Sum.inl)) s := by
  obtain ⟨s, ref⟩ := exists_refutableInSize_iff_not_satisfiable.mpr
    (CNF.not_satisfiable_cliqueColoring (n := n) hr)
  let embed : Fin (edgeCount n) ⊕ ((Fin k × Fin n) ⊕ (Fin n × Fin r)) →
      Fin (edgeCount n) ⊕ (((Fin k × Fin n) ⊕ Y) ⊕ ((Fin n × Fin r) ⊕ (Fin g ⊕ Z))) :=
    Sum.map id (Sum.map Sum.inl Sum.inl)
  obtain ⟨ls, pr, one, len⟩ := ref.relabel embed
  refine ⟨s, ls, pr.mono ?_, one, len⟩
  rw [CNF.cliqueColoring, CNF.toIneqs_appendShared]
  rintro _ ⟨_, (⟨E, hE, rfl⟩ | ⟨F, hF, rfl⟩), rfl⟩
  · refine .inl (.inl ⟨_, .inl ⟨E, hE, rfl⟩, ?_⟩)
    rw [Ineq.relabel_relabel, Ineq.relabel_relabel]
    exact congrArg (Ineq.relabel · E) (funext fun i => by cases i <;> rfl)
  · refine .inl (.inr ⟨_, .inl ⟨F, hF, rfl⟩, ?_⟩)
    rw [Ineq.relabel_relabel, Ineq.relabel_relabel]
    exact congrArg (Ineq.relabel · F) (funext fun i => by cases i <;> rfl)

private theorem helper_coeff {n k : ℕ} (f : (Fin k × Fin n → Bool) → Y → Bool)
    {E} (h : E ∈ cliqueWithHelpers f) :
    (∀ i, 0 ≤ E.coeff (.inl i)) ∧
    ∀ i j, E.coeff (.inl i) ≠ 0 → E.coeff (.inl j) ≠ 0 → i = j := by
  rcases h with ⟨L, hl, rfl⟩ | ⟨L, _, rfl⟩
  · have inj : Function.Injective
        (Sum.map id Sum.inl : Fin (edgeCount n) ⊕ Fin k × Fin n →
          Fin (edgeCount n) ⊕ ((Fin k × Fin n) ⊕ Y)) :=
      Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩
    have eq (i) := Ineq.coeff_relabel_apply inj L (.inl i)
    simp only [Sum.map_inl, id_eq] at eq
    obtain ⟨pos, unit⟩ := CNF.clique_toIneqs_unit_monotone n k
    simp only [eq]
    exact ⟨pos L hl, unit L hl⟩
  · have zero (i : Fin (edgeCount n)) : (L.relabel Sum.inr).coeff (.inl i) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    simp [zero]

/-- One-way helper sharing loses at most a factor two per bit in the size
of the separator, for any clique and coloring parameters. -/
public theorem clique_helpers_separator {n k c g : ℕ}
    (f : (Fin k × Fin n → Bool) → Y → Bool)
    (a : Fin g → ((Fin k × Fin n) ⊕ Y))
    (h : BitString (edgeCount n) → (Fin n × Fin c → Bool) →
      BitString g → Z → Bool)
    (proof : RefutableInSize (LinkedSystem (cliqueWithHelpers f) (coloringWithHelpers h)
      a (Sum.inr ∘ Sum.inl)) s) :
    ∃ D : MonRealDAG (edgeCount n) ℤ, D.size + 1 ≤ 2 ^ g * (3 * s + 1) ∧
      (∀ x, clique n k x = true → 0 ≤ D.eval x) ∧
      ∀ y, (graph y).Colorable c → D.eval y < 0 := by
  classical
  have witness (x : BitString (edgeCount n)) : ∃ q, clique n k x = true →
      (CNF.clique n k).eval (Sum.elim x q) = true := by
    by_cases ok : clique n k x = true
    · obtain ⟨q, hq⟩ := (CNF.exists_eval_clique_iff x).mpr ok
      exact ⟨q, fun _ => hq⟩
    · exact ⟨fun _ => false, fun e => (ok e).elim⟩
  choose q sat using witness
  let msg (x) := Sum.elim (q x) (f (q x)) ∘ a
  let p : Protocol (BitString (edgeCount n)) (BitString (edgeCount n)) (BitString g) :=
    .aliceSend g msg .output
  have depth : p.depth ≤ g := Protocol.depth_aliceSend_le (d := 0) (fun _ => le_rfl)
  suffices run : ∀ x, clique n k x = true → ∀ y, (graph y).Colorable c →
      CompletesLinks (cliqueWithHelpers f) (coloringWithHelpers h) a (Sum.inr ∘ Sum.inl)
        x y (p.run x y) by
    obtain ⟨D, size, sep⟩ := linked_separator (fun _ hL => (helper_coeff f hL).1)
      (fun _ hL => (helper_coeff f hL).2) p run proof
    exact ⟨D, size.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) depth)), sep⟩
  intro x hx y hy
  obtain ⟨z, hz⟩ := (CNF.exists_eval_coloring_iff y).mpr hy
  simp only [p, Protocol.run_aliceSend, Protocol.run_output]
  refine ⟨⟨Sum.elim (q x) (f (q x)), ?_, fun _ => rfl⟩,
    ⟨Sum.elim z (Sum.elim (msg x) (h y z (msg x))), ?_, fun _ => rfl⟩⟩
  · rintro _ (⟨L, hL, rfl⟩ | ⟨L, hL, rfl⟩)
    · simpa only [Ineq.holds_relabel, Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]
        using (CNF.holds_toIneqs_iff _ _).mpr (sat x hx) _ hL
    · exact (Ineq.holds_relabel _ _ _).mpr (hL _)
  · rintro _ (⟨L, hL, rfl⟩ | hL)
    · simpa only [Ineq.holds_relabel, Sum.elim_comp_map, Sum.elim_comp_inl, Function.comp_id]
        using (CNF.holds_toIneqs_iff _ _).mpr hz _ hL
    · exact hL _ _ _

end
end Cslib.Logic.PL.CuttingPlanes
