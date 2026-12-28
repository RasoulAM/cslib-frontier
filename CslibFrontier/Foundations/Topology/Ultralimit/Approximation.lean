/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Topology.Ultralimit
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Ultralimits as limits of approximating spaces

Suppose that the pointed ultralimit of spaces `X k` is complete, as it is along a non-principal
ultrafilter on `ℕ` or when every `X k` is complete. It is isometric to a proper metric space `Y` as
soon as there are maps `f k : X k → Y` that carry the base points to a convergent family, distort
distances on each ball by an amount tending to zero, and come close to every point of `Y`
(`Cslib.Ultralimit.IsApproximation`). The isometry sends the class of `x` to the limit of
`f k (x k)`. This limit exists because bounded sets in `Y` are relatively compact. The isometry has
dense range because the maps come close to every point, and is onto by completeness.

There are three consequences.

* The ultralimit of a constant family at a proper space is the space itself, over every ultrafilter
  on any index type [BridsonHaefliger1999, I.5.55, p. 79]. In contrast, properness cannot be
  weakened to completeness: an ultralimit of `{0, 1}`-valued discrete metric spaces again carries
  the `{0, 1}`-valued discrete metric, and for any infinite `{0, 1}`-valued discrete space the
  constant-family ultralimit along a non-principal ultrafilter on `ℕ` is uncountable
  [BridsonHaefliger1999, I.5.55, p. 79].
* If a sequence of pointed spaces converges to a proper space, their ultralimit along a
  non-principal ultrafilter on `ℕ` is isometric to the limit. Convergence is stated by
  approximating maps that respect the base points. Exercise I.5.52 of [BridsonHaefliger1999]
  (p. 79) is a related statement for proper spaces and pointed Gromov–Hausdorff convergence, that
  is, convergence of closed balls about the base points (Definition I.5.43, p. 76). The two notions
  of convergence are not compared here, and the exercise is not claimed.
* If compact spaces converge in the (unpointed) Gromov–Hausdorff metric along any ultrafilter, their
  ultralimit is isometric to the limit.

## Main definitions

* `Cslib.Ultralimit.IsApproximation`: maps approximating a space along an ultrafilter.

## Main results

* `Cslib.Ultralimit.IsApproximation.exists_isometryEquiv`: the ultralimit is the approximated
  space.
* `Cslib.Ultralimit.exists_isometryEquiv_const`: the ultralimit of a constant family.
* `Cslib.Ultralimit.dist_eq_one_of_ne`: the ultralimit of `{0, 1}`-valued discrete spaces is
  `{0, 1}`-valued discrete.
* `Cslib.Ultralimit.not_countable_const_of_discrete`: the ultralimit of a constant family at an
  infinite `{0, 1}`-valued discrete space along a non-principal ultrafilter on `ℕ` is uncountable.
* `Cslib.Ultralimit.exists_isometryEquiv_of_eventually_approx`: the ultralimit of a pointed
  convergent sequence with proper limit.
* `Cslib.Ultralimit.nonempty_isometryEquiv_of_tendsto_toGHSpace`: the ultralimit of a
  Gromov–Hausdorff convergent family of compact spaces.

## References

* [M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, I.5.43,
  I.5.52 and I.5.55][BridsonHaefliger1999]
-/

public section

open Filter Topology Metric Set

namespace Cslib.Ultralimit

variable {ι : Type*} {X : ι → Type*} [∀ k, PseudoMetricSpace (X k)] {Y : Type*} [MetricSpace Y]
  {ω : Ultrafilter ι} {o : ∀ k, X k} {p : Y} {f : ∀ k, X k → Y}

/-- The maps `f k : X k → Y` *approximate* the pointed space `(Y, p)` along `ω`: the images of the
base points converge to `p`, the distortion on each ball about the base points tends to zero, and
every point of `Y` is approached by images of points at bounded distance from the base points. -/
structure IsApproximation (ω : Ultrafilter ι) (o : ∀ k, X k) (p : Y) (f : ∀ k, X k → Y) :
    Prop where
  /-- The images of the base points converge to `p`. -/
  tendsto_base : Tendsto (fun k => f k (o k)) ω (𝓝 p)
  /-- The distortion on balls about the base points tends to zero. -/
  distortion (r : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in (ω : Filter ι), ∀ x y : X k,
    dist (o k) x ≤ r → dist (o k) y ≤ r → |dist (f k x) (f k y) - dist x y| ≤ ε
  /-- Every point is approached by images of points in a fixed ball. -/
  dense (y : Y) : ∃ r : ℝ, ∀ ε > 0, ∀ᶠ k in (ω : Filter ι),
    ∃ x : X k, dist (o k) x ≤ r ∧ dist (f k x) y ≤ ε

namespace IsApproximation

/-- Distances of images converge to the distance in the ultralimit. -/
private theorem tendsto_dist (h : IsApproximation ω o p f) (x y : Seq ω o) :
    Tendsto (fun k => dist (f k (x.val k)) (f k (y.val k))) ω
      (𝓝 (dist (Ultralimit.mk x) (Ultralimit.mk y))) := by
  obtain ⟨Cx, hx⟩ := x.property
  obtain ⟨Cy, hy⟩ := y.property
  have hz : Tendsto (fun k => dist (f k (x.val k)) (f k (y.val k)) - dist (x.val k) (y.val k)) ω
      (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h.distortion (max Cx Cy) (half_pos hε)] with k hk
    rw [Real.dist_0_eq_abs]
    exact (hk _ _ ((hx k).trans (le_max_left _ _)) ((hy k).trans (le_max_right _ _))).trans_lt
      (half_lt_self hε)
  simpa using hz.add (tendsto_dist_mk x y)

/-- In a proper space the images of a bounded sequence converge. -/
private theorem exists_tendsto [ProperSpace Y] (h : IsApproximation ω o p f) (x : Seq ω o) :
    ∃ y, Tendsto (fun k => f k (x.val k)) ω (𝓝 y) := by
  let R := dist (Ultralimit.mk x) (base ω o) + 1
  have hd : Tendsto (fun k => dist (f k (x.val k)) p) ω
      (𝓝 (dist (Ultralimit.mk x) (base ω o))) := by
    have h0 := h.tendsto_dist x ⟨o, 0, fun k => by simp⟩
    have h1 := tendsto_iff_dist_tendsto_zero.1 h.tendsto_base
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa [base] using h0.sub h1)
      (by simpa [base] using h0.add h1) (fun k => ?_) fun k => dist_triangle _ _ _
    have := dist_triangle_right (f k (x.val k)) (f k (o k)) p
    change dist (f k (x.val k)) (f k (o k)) - dist (f k (o k)) p ≤ _
    linarith
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall p R).ultrafilter_le_nhds
    (ω.map fun k => f k (x.val k)) (by
      rw [Ultrafilter.coe_map, le_principal_iff]
      exact (hd.eventually (gt_mem_nhds (lt_add_one _))).mono fun k hk => mem_closedBall.2 hk.le)
  exact ⟨y, hy⟩

/-- **The ultralimit of approximating spaces.** If maps `f k : X k → Y` approximate a proper space
`Y` and the ultralimit of the `X k` is complete, then it is isometric to `Y`, by the map that sends
the class of `x` to the limit of `f k (x k)`. In particular the base point goes to `p`. -/
theorem exists_isometryEquiv [ProperSpace Y] [CompleteSpace (Ultralimit ω o)]
    (h : IsApproximation ω o p f) :
    ∃ e : Ultralimit ω o ≃ᵢ Y, e (base ω o) = p ∧
      ∀ x : Seq ω o, Tendsto (fun k => f k (x.val k)) ω (𝓝 (e (Ultralimit.mk x))) := by
  choose g hg using h.exists_tendsto
  have hdist (x y : Seq ω o) : dist (g x) (g y) = dist (Ultralimit.mk x) (Ultralimit.mk y) :=
    tendsto_nhds_unique ((hg x).dist (hg y)) (h.tendsto_dist x y)
  -- The limit map on classes, through chosen representatives.
  let F : Ultralimit ω o → Y := fun z => g (mk_surjective z).choose
  have hF (x : Seq ω o) : F (Ultralimit.mk x) = g x := by
    rw [← dist_eq_zero, hdist, (mk_surjective (Ultralimit.mk x)).choose_spec, dist_self]
  have hiso : Isometry F := Isometry.of_dist_eq fun a b => by
    obtain ⟨x, rfl⟩ := mk_surjective a
    obtain ⟨y, rfl⟩ := mk_surjective b
    rw [hF, hF, hdist]
  have hdense : DenseRange F := by
    refine Metric.dense_iff.2 fun y ε hε => ?_
    obtain ⟨r, hr⟩ := h.dense y
    classical
    let x : ∀ k, X k := fun k =>
      if hk : ∃ x : X k, dist (o k) x ≤ r ∧ dist (f k x) y ≤ ε / 2 then hk.choose else o k
    have hx (k : ι) : dist (o k) (x k) ≤ max r 0 := by
      by_cases hk : ∃ x : X k, dist (o k) x ≤ r ∧ dist (f k x) y ≤ ε / 2
      · simpa only [x, dite_eq_left hk] using hk.choose_spec.1.trans (le_max_left _ _)
      · simp [x, hk]
    let s : Seq ω o := ⟨x, max r 0, hx⟩
    refine ⟨F (Ultralimit.mk s), mem_ball.2 (lt_of_le_of_lt ?_ (half_lt_self hε)), mem_range_self _⟩
    rw [hF]
    refine le_of_tendsto ((hg s).dist tendsto_const_nhds) ?_
    filter_upwards [hr (ε / 2) (half_pos hε)] with k hk
    simpa only [s, x, dite_eq_left hk] using hk.choose_spec.2
  have hsurj : Function.Surjective F := fun y => by
    have := hiso.isClosedEmbedding.isClosed_range.closure_eq
    rw [← mem_range, ← this]
    exact hdense y
  refine ⟨IsometryEquiv.mk (Equiv.ofBijective F ⟨hiso.injective, hsurj⟩) hiso, ?_, fun x => ?_⟩
  · exact (hF _).trans (tendsto_nhds_unique (hg _) h.tendsto_base)
  · change Tendsto _ _ (𝓝 (F (Ultralimit.mk x)))
    rw [hF]
    exact hg x

end IsApproximation

/-- **The ultralimit of a constant family** at a proper space is the space itself: every point of
the ultralimit is the class of exactly one constant sequence
[BridsonHaefliger1999, I.5.55, p. 79]. -/
theorem exists_isometryEquiv_const [ProperSpace Y] (ω : Ultrafilter ι) (p : Y) :
    ∃ e : Y ≃ᵢ Ultralimit ω (fun _ : ι => p),
      ∀ y, e y = mk ⟨fun _ => y, dist p y, fun _ => le_rfl⟩ := by
  have h : IsApproximation ω (fun _ : ι => p) p fun _ => id :=
    { tendsto_base := tendsto_const_nhds
      distortion := fun r ε hε => Eventually.of_forall fun k x y _ _ => by simpa using hε.le
      dense := fun y => ⟨dist p y, fun ε hε => Eventually.of_forall fun k =>
        ⟨y, le_rfl, by simpa using hε.le⟩⟩ }
  obtain ⟨e, -, he⟩ := h.exists_isometryEquiv
  refine ⟨e.symm, fun y => ?_⟩
  rw [IsometryEquiv.symm_apply_eq]
  exact tendsto_nhds_unique tendsto_const_nhds (he ⟨fun _ => y, dist p y, fun _ => le_rfl⟩)

/-- **Ultralimit of discrete metric spaces.** If `ω`-almost every factor `X k` carries the
`{0, 1}`-valued discrete metric (`dist x y = 1` for `x ≠ y`), then their pointed ultralimit along
`ω` also carries the `{0, 1}`-valued discrete metric [BridsonHaefliger1999, I.5.55, p. 79]. -/
theorem dist_eq_one_of_ne
    (hdisc : ∀ᶠ k in (ω : Filter ι), ∀ x y : X k, x ≠ y → dist x y = 1)
    {u v : Ultralimit ω o} (huv : u ≠ v) : dist u v = 1 := by
  obtain ⟨x, rfl⟩ := mk_surjective u
  obtain ⟨y, rfl⟩ := mk_surjective v
  rcases ω.mem_or_compl_mem {k | x.val k = y.val k} with heq | hne
  · exfalso
    apply huv
    rw [← dist_eq_zero]
    exact tendsto_nhds_unique (tendsto_dist_mk x y)
      (tendsto_const_nhds.congr' (Filter.mem_of_superset heq fun k hk => by
        change (0 : ℝ) = dist (x.val k) (y.val k)
        rw [show x.val k = y.val k from hk, dist_self]))
  · exact tendsto_nhds_unique (tendsto_dist_mk x y)
      (tendsto_const_nhds.congr' (Filter.mem_of_superset (Filter.inter_mem hne hdisc)
        fun k hk => (hk.2 _ _ hk.1).symm))

/-- **Uncountability of a non-principal ultralimit of a constant infinite `{0, 1}`-discrete
space.** If `Y` is an infinite pseudometric space with the `{0, 1}`-valued discrete metric
(`dist x y = 1` for `x ≠ y`), then the pointed ultralimit of the constant sequence at `Y` along any
non-principal ultrafilter on `ℕ` is uncountable [BridsonHaefliger1999, I.5.55, p. 79]. In
particular, properness in `Cslib.Ultralimit.exists_isometryEquiv_const` cannot be weakened to
completeness. -/
theorem not_countable_const_of_discrete {Y : Type*} [PseudoMetricSpace Y] [Infinite Y]
    (hdisc : ∀ x y : Y, x ≠ y → dist x y = 1) {ω : Ultrafilter ℕ}
    (hω : (ω : Filter ℕ) ≤ atTop) (p : Y) :
    ¬ Countable (Ultralimit ω (fun _ : ℕ => p)) := by
  classical
  intro hcount
  obtain ⟨g, hg⟩ := exists_injective_nat (Ultralimit ω (fun _ : ℕ => p))
  let enc : List Bool ↪ ℕ := ⟨Encodable.encode, Encodable.encode_injective⟩
  let emb : List Bool ↪ Y := enc.trans (Infinite.natEmbedding Y)
  let seq (s : Set ℕ) : Seq ω (fun _ : ℕ => p) :=
    ⟨fun k => emb (List.ofFn fun i : Fin k => decide (i.val ∈ s)), 1, fun k => by
      by_cases h : p = emb (List.ofFn fun i : Fin k => decide (i.val ∈ s))
      · simp [h]
      · rw [hdisc _ _ h]⟩
  refine Function.cantor_injective (fun s => g (mk (seq s))) fun s t hst => ?_
  by_contra hne
  have hneq : ∃ n : ℕ, decide (n ∈ s) ≠ decide (n ∈ t) := by
    by_contra hall
    push Not at hall
    apply hne
    ext n
    simpa using hall n
  obtain ⟨n, hn⟩ := hneq
  have hdist : dist (mk (seq s)) (mk (seq t)) = 1 := by
    refine tendsto_nhds_unique (tendsto_dist_mk (seq s) (seq t))
      (tendsto_const_nhds.congr' (Filter.mem_of_superset (hω (mem_atTop (n + 1))) fun k hk => ?_))
    have hnk : n < k := Nat.lt_of_succ_le hk
    have hne_k : (seq s).val k ≠ (seq t).val k := fun heq =>
      hn (congrFun (List.ofFn_inj.1 (emb.injective heq)) ⟨n, hnk⟩)
    exact (hdisc _ _ hne_k).symm
  have hmk : mk (seq s) = mk (seq t) := hg hst
  rw [hmk, dist_self] at hdist
  norm_num at hdist

/-- Concrete boundary witness: `ProperSpace` in `exists_isometryEquiv_const` cannot be weakened to
`CompleteSpace` — `List Unit` with the `{0, 1}`-valued discrete metric is countably infinite and
complete, yet admits no isometry onto its constant ultralimit along a non-principal ultrafilter on
`ℕ`. -/
private example :
    ∃ (Y : Type) (_ : MetricSpace Y), CompleteSpace Y ∧
      ∃ (ω : Ultrafilter ℕ) (p : Y),
        IsEmpty (Y ≃ᵢ Ultralimit ω (fun _ : ℕ => p)) := by
  let m : MetricSpace (List Unit) :=
    { dist := fun x y => if x = y then 0 else 1
      dist_self := fun x => by simp
      dist_comm := fun x y => by by_cases h : x = y <;> simp [h, eq_comm]
      dist_triangle := fun x y z => by
        by_cases h1 : x = z
        · simp only [h1, ↓reduceIte]
          split_ifs <;> norm_num
        · by_cases h2 : x = y
          · subst h2
            simp [h1]
          · simp only [h1, h2, ↓reduceIte]
            split_ifs <;> norm_num
      eq_of_dist_eq_zero := fun {x y} h => by
        by_contra hne
        simp [hne] at h }
  have hdisc : ∀ x y : List Unit, x ≠ y → dist x y = 1 := fun _ _ h => ite_eq_right h
  have hcomp : CompleteSpace (List Unit) := Metric.complete_of_cauchySeq_tendsto fun u hu => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu 1 one_pos
    refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_⟩
    by_contra hne
    have hlt := hN n hn N le_rfl
    rw [hdisc _ _ hne] at hlt
    exact lt_irrefl 1 hlt
  refine ⟨List Unit, m, hcomp, Ultrafilter.of atTop, [], ?_⟩
  exact ⟨fun e => not_countable_const_of_discrete hdisc
    (Ultrafilter.of_le atTop) [] e.symm.injective.countable⟩

/-- **Ultralimits and pointed Gromov–Hausdorff limits.** Let `(Y, p)` be a proper pointed space
such that for all `r` and `ε > 0`, for all large `k` some map `X k → Y` moves the base point to
within `ε` of `p`, distorts distances on the `r`-ball about `o k` by at most `ε`, and comes within
`ε` of every point of the `(r - ε)`-ball about `p` on that `r`-ball. Then along every non-principal
ultrafilter on `ℕ` the ultralimit of the `X k` is isometric to `Y`, with base point `p`.

Compare [BridsonHaefliger1999, Exercise I.5.52, p. 79], which uses Gromov–Hausdorff convergence of
closed balls about the base points; that convergence is not compared with the one used here.
Properness of `Y` is assumed, and none is needed of the `X k`. -/
theorem exists_isometryEquiv_of_eventually_approx {X : ℕ → Type*} [∀ k, PseudoMetricSpace (X k)]
    [ProperSpace Y] {ω : Ultrafilter ℕ} (hω : (ω : Filter ℕ) ≤ atTop) {o : ∀ k, X k} {p : Y}
    (h : ∀ r ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∃ f : X k → Y, dist (f (o k)) p ≤ ε ∧
      (∀ x y, dist (o k) x ≤ r → dist (o k) y ≤ r → |dist (f x) (f y) - dist x y| ≤ ε) ∧
      ∀ y, dist p y ≤ r - ε → ∃ x, dist (o k) x ≤ r ∧ dist (f x) y ≤ ε) :
    ∃ e : Ultralimit ω o ≃ᵢ Y, e (base ω o) = p := by
  classical
  let P (k n : ℕ) (f : X k → Y) : Prop := dist (f (o k)) p ≤ 1 / ((n : ℝ) + 1) ∧
    (∀ x y, dist (o k) x ≤ n → dist (o k) y ≤ n →
      |dist (f x) (f y) - dist x y| ≤ 1 / ((n : ℝ) + 1)) ∧
    ∀ y, dist p y ≤ n - 1 / ((n : ℝ) + 1) →
      ∃ x, dist (o k) x ≤ n ∧ dist (f x) y ≤ 1 / ((n : ℝ) + 1)
  -- At each `k` use the best scale `n ≤ k` that has a map.
  let n (k : ℕ) : ℕ := Nat.findGreatest (fun m => ∃ f, P k m f) k
  let f (k : ℕ) : X k → Y := if hk : ∃ f, P k (n k) f then hk.choose else fun _ => p
  have hP (N : ℕ) : ∀ᶠ k in (ω : Filter ℕ), N ≤ n k ∧ P k (n k) (f k) := by
    filter_upwards [hω (h N (1 / ((N : ℝ) + 1)) Nat.one_div_pos_of_nat), hω (mem_atTop N)]
      with k hk hNk
    have hn : ∃ f, P k (n k) f :=
      Nat.findGreatest_spec (P := fun m => ∃ f, P k m f) hNk hk
    refine ⟨Nat.le_findGreatest hNk hk, ?_⟩
    simpa only [f, dite_eq_left hn] using hn.choose_spec
  -- Eventually the scale is as fine and as large as wanted.
  have hsmall (r : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in (ω : Filter ℕ),
      r ≤ n k ∧ 1 / ((n k : ℝ) + 1) ≤ ε ∧ P k (n k) (f k) := by
    obtain ⟨A, hA⟩ := exists_nat_ge r
    obtain ⟨B, hB⟩ := exists_nat_one_div_lt hε
    filter_upwards [hP (max A B)] with k hk
    exact ⟨hA.trans (Nat.cast_le.2 ((le_max_left _ _).trans hk.1)),
      (Nat.one_div_le_one_div ((le_max_right _ _).trans hk.1)).trans hB.le, hk.2⟩
  have ha : IsApproximation ω o p f :=
    { tendsto_base := Metric.tendsto_nhds.2 fun ε hε => by
        filter_upwards [hsmall 0 (half_pos hε)] with k hk
        exact (hk.2.2.1.trans hk.2.1).trans_lt (half_lt_self hε)
      distortion := fun r ε hε => by
        filter_upwards [hsmall r hε] with k hk x y hx hy
        exact (hk.2.2.2.1 x y (hx.trans hk.1) (hy.trans hk.1)).trans hk.2.1
      dense := fun y => ⟨dist p y + 3, fun ε hε => by
        filter_upwards [hsmall (dist p y + 1) (lt_min hε one_pos)] with k hk
        obtain ⟨hr, hs, h0, hd, hc⟩ := hk
        have hs1 := hs.trans (min_le_right _ _)
        obtain ⟨x, hx, hxy⟩ := hc y (by linarith)
        refine ⟨x, ?_, hxy.trans (hs.trans (min_le_left _ _))⟩
        have hdx := (abs_le.1 (hd (o k) x (by simp) hx)).1
        have h1 := dist_triangle4 (f k (o k)) p y (f k x)
        rw [dist_comm y] at h1
        linarith⟩ }
  have := completeSpace (o := o) hω
  obtain ⟨e, he, -⟩ := ha.exists_isometryEquiv
  exact ⟨e, he⟩

section GromovHausdorff

open GromovHausdorff

/-- Two compact spaces have a map between them with distortion at most twice their
Gromov–Hausdorff distance, whose image is that close to every point. -/
private theorem exists_map_of_ghDist (A B : Type*) [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MetricSpace B] [CompactSpace B] [Nonempty B] :
    ∃ g : A → B, (∀ x y, |dist (g x) (g y) - dist x y| ≤ 2 * ghDist A B) ∧
      ∀ b, ∃ a, dist (g a) b ≤ 2 * ghDist A B := by
  obtain ⟨Φ, Ψ, hΦ, hΨ, hd⟩ := ghDist_eq_hausdorffDist A B
  have cA := isCompact_range hΦ.continuous
  have cB := isCompact_range hΨ.continuous
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded (range_nonempty Φ) (range_nonempty Ψ)
    cA.isBounded cB.isBounded
  have hg (a : A) : ∃ b, dist (Φ a) (Ψ b) ≤ ghDist A B := by
    obtain ⟨_, ⟨b, rfl⟩, hb⟩ := cB.exists_infDist_eq_dist (range_nonempty Ψ) (Φ a)
    exact ⟨b, by rw [← hb, hd]; exact infDist_le_hausdorffDist_of_mem (mem_range_self a) fin⟩
  have hs (b : B) : ∃ a, dist (Ψ b) (Φ a) ≤ ghDist A B := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := cA.exists_infDist_eq_dist (range_nonempty Φ) (Ψ b)
    refine ⟨a, ?_⟩
    rw [← ha, hd, hausdorffDist_comm]
    exact infDist_le_hausdorffDist_of_mem (mem_range_self b) (by rwa [hausdorffEDist_comm])
  choose g hg using hg
  refine ⟨g, fun x y => ?_, fun b => ?_⟩
  · rw [← hΨ.dist_eq, ← hΦ.dist_eq, ← Real.dist_eq]
    refine (dist_dist_dist_le _ _ _ _).trans ?_
    rw [dist_comm (Ψ (g x)), dist_comm (Ψ (g y))]
    linarith [hg x, hg y]
  · obtain ⟨a, ha⟩ := hs b
    refine ⟨a, ?_⟩
    rw [← hΨ.dist_eq]
    have := dist_triangle_left (Ψ (g a)) (Ψ b) (Φ a)
    rw [dist_comm (Φ a) (Ψ b)] at this
    linarith [hg a]

/-- **Ultralimits and Gromov–Hausdorff limits.** If compact spaces `X k` converge to a compact
space `Y` in the Gromov–Hausdorff metric along `ω`, then their ultralimit is isometric to `Y`, for
any base points. Compare [BridsonHaefliger1999, Exercise I.5.52, p. 79], which uses pointed
convergence of proper spaces. A sequence that converges in the usual sense converges along
every non-principal ultrafilter on `ℕ`. -/
theorem nonempty_isometryEquiv_of_tendsto_toGHSpace {X : ι → Type*} [∀ k, MetricSpace (X k)]
    [∀ k, CompactSpace (X k)] [∀ k, Nonempty (X k)] [CompactSpace Y] [Nonempty Y]
    (o : ∀ k, X k)
    (h : Tendsto (fun k => toGHSpace (X k)) ω (𝓝 (toGHSpace Y))) :
    Nonempty (Ultralimit ω o ≃ᵢ Y) := by
  choose g hg hs using fun k => exists_map_of_ghDist (X k) Y
  have hδ : Tendsto (fun k => 2 * ghDist (X k) Y) ω (𝓝 0) := by
    simpa [ghDist] using (tendsto_iff_dist_tendsto_zero.1 h).const_mul 2
  obtain ⟨p, -, hp⟩ := (isCompact_univ (X := Y)).ultrafilter_le_nhds
    (ω.map fun k => g k (o k)) (by simp)
  have ha : IsApproximation ω o p g :=
    { tendsto_base := hp
      distortion := fun r ε hε => (hδ.eventually (gt_mem_nhds hε)).mono fun k hk x y _ _ =>
        (hg k x y).trans hk.le
      dense := fun y => ⟨diam (univ : Set Y) + 1, fun ε hε => by
        filter_upwards [hδ.eventually (gt_mem_nhds hε), hδ.eventually (gt_mem_nhds one_pos)]
          with k hk h1
        obtain ⟨x, hx⟩ := hs k y
        refine ⟨x, ?_, hx.trans hk.le⟩
        have hdiam := dist_le_diam_of_mem isCompact_univ.isBounded
          (mem_univ (g k (o k))) (mem_univ (g k x))
        linarith [(abs_le.1 (hg k (o k) x)).1]⟩ }
  obtain ⟨e, -⟩ := ha.exists_isometryEquiv
  exact ⟨e⟩

end GromovHausdorff

end Cslib.Ultralimit
