/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Net labels of layout shapes, checked

An extraction of a layout assigns every shape (a rectangle on a layer) a net. This file checks
such an assignment and proves that a checked assignment is exactly the partition of the shapes
into connected components (`Cslib.Layout.label_eq_iff_connected`). The extractor that proposes
the labels is not trusted.

Two relations between shapes enter, one per direction:

* **touch**, any contact (for rectangles: a shared point, a corner included). Shapes that touch
  might be connected, so they must not carry different nets: **no short**
  (`Cslib.Layout.NoShort`), checked with the generous relation.
* **link**, a contact that certainly conducts (for rectangles on the same layer: a shared edge of
  positive length or an overlap, `Cslib.Layout.Rect.joins`; across different layers such as a cut
  layer and a conducting layer: a positive-area overlap, `Cslib.Layout.Rect.overlaps`, leaving full
  via enclosure to DRC). Every net must be connected by links: **no open**, checked either in list
  order (`Cslib.Layout.connCheck`, where each shape whose label occurred before links to an earlier
  shape with that label) or independently of list order (`Cslib.Layout.allNetsConnected`, by
  breadth-first reachability within each net).

When every link is a touch, the two checks make the labels exactly the components of the link
relation, and also exactly the components of the touch relation
(`Cslib.Layout.label_eq_iff_touchConnected`): a corner-only contact (or an edge-only contact across
different layers) can neither join two nets nor be the only connection inside one. For rectangles
on layers, the relations are `Cslib.Layout.LayerRect.contact` and `Cslib.Layout.LayerRect.link`:
the rectangles touch (`Cslib.Layout.Rect.touches`), join on the same layer
(`Cslib.Layout.Rect.joins`), or overlap across layers (`Cslib.Layout.Rect.overlaps`) on integer
coordinates, and the layer stack joins their layers (the same conducting layer, or a cut layer and
a layer it connects).

## Main definitions

* `Cslib.Layout.Rect`, `Cslib.Layout.Rect.Mem`, `Cslib.Layout.Rect.touches`,
  `Cslib.Layout.Rect.joins`, `Cslib.Layout.Rect.overlaps`: closed axis-aligned rectangles, their
  points, any contact, contact along a positive length, and positive-area overlap.
* `Cslib.Layout.LayerRect`, `Cslib.Layout.LayerRect.contact`, `Cslib.Layout.LayerRect.link`:
  rectangles on layers and the two contact relations for a layer stack.
* `Cslib.Layout.NoShort`, `Cslib.Layout.connCheck`, `Cslib.Layout.allNetsConnected`: the no-short
  and no-open checks.
* `Cslib.Layout.Linked`: contact between two labelled shapes of a list.

## Main results

* `Cslib.Layout.label_eq_iff_connected`, `Cslib.Layout.label_eq_iff_touchConnected`,
  `Cslib.Layout.label_eq_iff_connected_of_allNetsConnected`: under both checks, equal labels mean
  connected by links, and by touches.
* `Cslib.Layout.Rect.touches_iff`, `Cslib.Layout.Rect.joins_iff`: rectangles touch when they
  share a point, and join when they share two different points.
* `Cslib.Layout.noShort_of_sweep`: soundness of the no-short check by a sweep over shapes
  sorted by their left edge (each shape is compared only with the shapes starting before its
  right edge).
-/

@[expose] public section

namespace Cslib.Layout

/-! ### Connected components from a labelling -/

section Generic

variable {α : Type} (adj : α → α → Bool)

/-- Two labelled shapes of the list `ls` are in contact (in either order). -/
def Linked (ls : List (α × Nat)) (p q : α × Nat) : Prop :=
  p ∈ ls ∧ q ∈ ls ∧ (adj p.1 q.1 = true ∨ adj q.1 p.1 = true)

/-- **No short**: shapes in contact carry the same label. -/
def NoShort (ls : List (α × Nat)) : Prop :=
  ∀ p ∈ ls, ∀ q ∈ ls, adj p.1 q.1 = true → p.2 = q.2

instance (ls : List (α × Nat)) : Decidable (NoShort adj ls) :=
  inferInstanceAs (Decidable (∀ p ∈ ls, ∀ q ∈ ls, _))

/-- **No open**, shape by shape: each shape either has a label not seen before, or touches an
earlier shape with its label. `seen` holds the shapes already checked. -/
def connCheck : List (α × Nat) → List (α × Nat) → Bool
  | _, [] => true
  | seen, x :: rest =>
    (seen.all (fun y => y.2 != x.2) ||
      seen.any (fun y => y.2 == x.2 && (adj y.1 x.1 || adj x.1 y.1))) &&
      connCheck (seen ++ [x]) rest

variable {adj}

private theorem linked_symm {ls : List (α × Nat)} {p q : α × Nat} (h : Linked adj ls p q) :
    Linked adj ls q p :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem rtg_symm {ls : List (α × Nat)} {p q : α × Nat}
    (h : Relation.ReflTransGen (Linked adj ls) p q) :
    Relation.ReflTransGen (Linked adj ls) q p := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact .head (linked_symm hbc) ih

/-- Shapes joined by contacts carry the same label, if there is no short. -/
theorem label_eq_of_connected {ls : List (α × Nat)} (hs : NoShort adj ls) {p q : α × Nat}
    (h : Relation.ReflTransGen (Linked adj ls) p q) : p.2 = q.2 := by
  induction h with
  | refl => rfl
  | tail _ hbc ih =>
    obtain ⟨hb, hc, hbc | hcb⟩ := hbc
    · exact ih.trans (hs _ hb _ hc hbc)
    · exact ih.trans (hs _ hc _ hb hcb).symm

private theorem connected_of_connCheck {ls : List (α × Nat)} :
    ∀ (seen rest : List (α × Nat)), connCheck adj seen rest = true →
      (∀ x ∈ seen ++ rest, x ∈ ls) →
      (∀ a ∈ seen, ∀ b ∈ seen, a.2 = b.2 → Relation.ReflTransGen (Linked adj ls) a b) →
      ∀ a ∈ seen ++ rest, ∀ b ∈ seen ++ rest, a.2 = b.2 →
        Relation.ReflTransGen (Linked adj ls) a b
  | seen, [], _, _, hI => by simpa using hI
  | seen, x :: rest, hc, hsub, hI => by
    simp only [connCheck, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
      List.any_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    obtain ⟨hx, hrest⟩ := hc
    have hsub' : ∀ y ∈ (seen ++ [x]) ++ rest, y ∈ ls := by
      intro y hy; exact hsub y (by simpa using hy)
    -- every earlier shape with `x`'s label is connected to `x`
    have hxl : ∀ a ∈ seen, a.2 = x.2 → Relation.ReflTransGen (Linked adj ls) a x := by
      intro a ha hax
      rcases hx with hnew | ⟨y, hy, hyx, hadj⟩
      · exact absurd hax (hnew a ha)
      · have hyl : y ∈ ls := hsub y (by simp [hy])
        have hxl : x ∈ ls := hsub x (by simp)
        exact .tail (hI a ha y hy (hax.trans hyx.symm)) ⟨hyl, hxl, hadj⟩
    have hI' : ∀ a ∈ seen ++ [x], ∀ b ∈ seen ++ [x], a.2 = b.2 →
        Relation.ReflTransGen (Linked adj ls) a b := by
      intro a ha b hb hab
      simp only [List.mem_append, List.mem_singleton] at ha hb
      rcases ha with ha | rfl <;> rcases hb with hb | rfl
      · exact hI a ha b hb hab
      · exact hxl a ha hab
      · exact rtg_symm (hxl b hb hab.symm)
      · exact .refl
    have := connected_of_connCheck (seen ++ [x]) rest hrest hsub' hI'
    simpa using this

/-- A chain of links is a chain of touches, when every link is a touch. -/
theorem connected_mono {touch link : α → α → Bool}
    (hlt : ∀ a b, link a b = true → touch a b = true) {ls : List (α × Nat)} {p q : α × Nat}
    (h : Relation.ReflTransGen (Linked link ls) p q) :
    Relation.ReflTransGen (Linked touch ls) p q := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih =>
    obtain ⟨hb, hc, hl⟩ := hbc
    exact .tail ih ⟨hb, hc, hl.imp (hlt _ _) (hlt _ _)⟩

/-- **Checked labels are the connected components**: if every link is a touch, no two touching
shapes carry different labels and every label's shapes are grown by links (`connCheck`), then
two shapes of the list carry the same label exactly when a chain of links joins them. -/
theorem label_eq_iff_connected {touch link : α → α → Bool}
    (hlt : ∀ a b, link a b = true → touch a b = true) {ls : List (α × Nat)}
    (hs : NoShort touch ls) (hc : connCheck link [] ls = true) {p q : α × Nat} (hp : p ∈ ls)
    (hq : q ∈ ls) :
    p.2 = q.2 ↔ Relation.ReflTransGen (Linked link ls) p q :=
  ⟨fun h => connected_of_connCheck [] ls hc (by simp) (by simp) p (by simpa) q (by simpa) h,
    fun h => label_eq_of_connected hs (connected_mono hlt h)⟩

/-- Under the same checks, the labels are also the components of the touch relation: touches
join no more shapes than links do. -/
theorem label_eq_iff_touchConnected {touch link : α → α → Bool}
    (hlt : ∀ a b, link a b = true → touch a b = true) {ls : List (α × Nat)}
    (hs : NoShort touch ls) (hc : connCheck link [] ls = true) {p q : α × Nat} (hp : p ∈ ls)
    (hq : q ∈ ls) :
    p.2 = q.2 ↔ Relation.ReflTransGen (Linked touch ls) p q :=
  ⟨fun h => connected_mono hlt ((label_eq_iff_connected hlt hs hc hp hq).1 h),
    label_eq_of_connected hs⟩

/-- Breadth-first expansion of one net's shapes from `reached` into `rem` under symmetric `adj`,
bounded by `fuel` steps. -/
def reachStep (adj : α → α → Bool) :
    Nat → List (α × Nat) → List (α × Nat) → Bool
  | _, _, [] => true
  | 0, _, _ :: _ => false
  | fuel + 1, reached, rem =>
    let (found, still) := rem.partition fun y =>
      reached.any fun x => adj x.1 y.1 || adj y.1 x.1
    if found.isEmpty then false
    else reachStep adj fuel (found ++ reached) still

/-- Check connectivity of every distinct net appearing in `rest` (skipping labels in `seen`)
within `ls`. -/
def allNetsConnectedAux (adj : α → α → Bool) (ls : List (α × Nat)) :
    List Nat → List (α × Nat) → Bool
  | _, [] => true
  | seen, x :: rest =>
    if seen.contains x.2 then allNetsConnectedAux adj ls seen rest
    else
      let net := ls.filter (·.2 == x.2)
      (match net with
        | [] => true
        | seed :: more => reachStep adj more.length [seed] more) &&
        allNetsConnectedAux adj ls (x.2 :: seen) rest

/-- **Order-independent no open**: every net appearing in `ls` forms a single connected component
under symmetric `adj`, regardless of the order of shapes in `ls`. -/
def allNetsConnected (adj : α → α → Bool) (ls : List (α × Nat)) : Bool :=
  allNetsConnectedAux adj ls [] ls

private theorem connected_of_reachStep {ls : List (α × Nat)} :
    ∀ (fuel : Nat) (reached rem : List (α × Nat)),
      reachStep adj fuel reached rem = true →
      (∀ x ∈ reached ++ rem, x ∈ ls) →
      (∀ a ∈ reached, ∀ b ∈ reached, Relation.ReflTransGen (Linked adj ls) a b) →
      ∀ a ∈ reached ++ rem, ∀ b ∈ reached ++ rem,
        Relation.ReflTransGen (Linked adj ls) a b
  | _, reached, [], _, _, hI => by simpa using hI
  | 0, _, _ :: _, hc, _, _ => by simp [reachStep] at hc
  | fuel + 1, reached, x :: rest, hc, hsub, hI => by
    simp only [reachStep] at hc
    split at hc
    · cases hc
    · set p := fun y : α × Nat => reached.any fun z => adj z.1 y.1 || adj y.1 z.1
      set found := ((x :: rest).partition p).1
      set still := ((x :: rest).partition p).2
      have hreach : ∀ a ∈ found ++ reached, ∃ z ∈ reached,
          Relation.ReflTransGen (Linked adj ls) a z := by
        intro a ha
        rcases List.mem_append.1 ha with ha | ha
        · simp only [found, List.partition_eq_filter_filter, List.mem_filter, p,
            List.any_eq_true, Bool.or_eq_true] at ha
          obtain ⟨hm, z, hz, hadj⟩ := ha
          exact ⟨z, hz, .single ⟨hsub a (by simp [hm]), hsub z (by simp [hz]), hadj.symm⟩⟩
        · exact ⟨a, ha, .refl⟩
      have hI' : ∀ a ∈ found ++ reached, ∀ b ∈ found ++ reached,
          Relation.ReflTransGen (Linked adj ls) a b := fun a ha b hb => by
        obtain ⟨za, hza, h1⟩ := hreach a ha
        obtain ⟨zb, hzb, h2⟩ := hreach b hb
        exact h1.trans ((hI za hza zb hzb).trans (rtg_symm h2))
      have hsub' : ∀ y ∈ (found ++ reached) ++ still, y ∈ ls := fun y hy => by
        have : y ∈ reached ++ x :: rest := by
          simp only [found, still, List.partition_eq_filter_filter, List.mem_append,
            List.mem_filter] at hy ⊢
          grind
        exact hsub y this
      have hrec := connected_of_reachStep fuel (found ++ reached) still hc hsub' hI'
      have hmem : ∀ y ∈ reached ++ x :: rest, y ∈ (found ++ reached) ++ still := fun y hy => by
        simp only [found, still, List.partition_eq_filter_filter, List.mem_append,
          List.mem_filter] at hy ⊢
        grind
      exact fun a ha b hb => hrec a (hmem a ha) b (hmem b hb)

private theorem connected_of_allNetsConnectedAux {ls : List (α × Nat)} :
    ∀ (seen : List Nat) (rest : List (α × Nat)),
      allNetsConnectedAux adj ls seen rest = true →
      (∀ n ∈ seen, ∀ a ∈ ls, ∀ b ∈ ls, a.2 = n → b.2 = n →
        Relation.ReflTransGen (Linked adj ls) a b) →
      ∀ x ∈ rest, ∀ a ∈ ls, ∀ b ∈ ls, a.2 = x.2 → b.2 = x.2 →
        Relation.ReflTransGen (Linked adj ls) a b
  | _, [], _, _, _, hx, _, _, _, _, _, _ => by cases hx
  | seen, x :: rest, hc, hseen, y, hy, a, ha, b, hb, hax, hbx => by
    simp only [allNetsConnectedAux] at hc
    split_ifs at hc with hs
    · rcases List.mem_cons.1 hy with hyx | hy'
      · exact hseen x.2 (List.contains_iff_mem.1 hs) a ha b hb (hax.trans (congrArg Prod.snd hyx))
          (hbx.trans (congrArg Prod.snd hyx))
      · exact connected_of_allNetsConnectedAux seen rest hc hseen y hy' a ha b hb hax hbx
    · simp only [Bool.and_eq_true] at hc
      have hnet : ∀ u ∈ ls, ∀ v ∈ ls, u.2 = x.2 → v.2 = x.2 →
          Relation.ReflTransGen (Linked adj ls) u v := fun u hu v hv hux hvx => by
        have huf : u ∈ ls.filter (·.2 == x.2) := List.mem_filter.2 ⟨hu, beq_iff_eq.2 hux⟩
        have hvf : v ∈ ls.filter (·.2 == x.2) := List.mem_filter.2 ⟨hv, beq_iff_eq.2 hvx⟩
        cases hfilt : ls.filter (·.2 == x.2) with
        | nil => simp [hfilt] at huf
        | cons seed more =>
          rw [hfilt] at hc huf hvf
          exact connected_of_reachStep more.length [seed] more hc.1
            (fun z hz => by
              have hzf : z ∈ ls.filter (·.2 == x.2) := by simpa [hfilt] using hz
              exact (List.mem_filter.1 hzf).1)
            (fun _ h1 _ h2 => by grind) u huf v hvf
      rcases List.mem_cons.1 hy with hyx | hy'
      · exact hnet a ha b hb (hax.trans (congrArg Prod.snd hyx))
          (hbx.trans (congrArg Prod.snd hyx))
      · exact connected_of_allNetsConnectedAux (x.2 :: seen) rest hc.2
          (fun n hn => match List.mem_cons.1 hn with
            | .inl hnx => hnx ▸ hnet
            | .inr hn' => hseen n hn')
          y hy' a ha b hb hax hbx

/-- **Order-independent checked labels are the connected components**: if every link is a touch,
no two touching shapes carry different labels and every net passes `allNetsConnected`, then two
shapes of the list carry the same label exactly when a chain of links joins them. -/
theorem label_eq_iff_connected_of_allNetsConnected {touch link : α → α → Bool}
    (hlt : ∀ a b, link a b = true → touch a b = true) {ls : List (α × Nat)}
    (hs : NoShort touch ls) (hc : allNetsConnected link ls = true) {p q : α × Nat}
    (hp : p ∈ ls) (hq : q ∈ ls) :
    p.2 = q.2 ↔ Relation.ReflTransGen (Linked link ls) p q :=
  ⟨fun h => connected_of_allNetsConnectedAux [] ls hc (by simp) p hp p hp q hq rfl h.symm,
    fun h => label_eq_of_connected hs (connected_mono hlt h)⟩

end Generic

/-! ### Rectangles -/

/-- A closed axis-aligned rectangle `[x0, x1] × [y0, y1]` with integer coordinates (database
units). -/
structure Rect where
  /-- Left edge. -/
  x0 : Int
  /-- Bottom edge. -/
  y0 : Int
  /-- Right edge. -/
  x1 : Int
  /-- Top edge. -/
  y1 : Int
  deriving DecidableEq, Repr

/-- The point `p` lies in the closed rectangle `r` (no point lies in an inverted rectangle,
one with `x1 < x0` or `y1 < y0`). -/
def Rect.Mem (r : Rect) (p : Int × Int) : Prop :=
  r.x0 ≤ p.1 ∧ p.1 ≤ r.x1 ∧ r.y0 ≤ p.2 ∧ p.2 ≤ r.y1

/-- Two closed rectangles touch or overlap: they share a point (a shared edge or corner counts;
see `Cslib.Layout.Rect.touches_iff`). Each interval `[x0, x1]`, `[y0, y1]` must be non-empty and
meet the other's, so an inverted rectangle touches nothing. -/
def Rect.touches (r s : Rect) : Bool :=
  decide ((r.x0 ≤ r.x1 ∧ s.x0 ≤ s.x1 ∧ r.x0 ≤ s.x1 ∧ s.x0 ≤ r.x1) ∧
    (r.y0 ≤ r.y1 ∧ s.y0 ≤ s.y1 ∧ r.y0 ≤ s.y1 ∧ s.y0 ≤ r.y1))

/-- Rectangles touch exactly when they share a point. -/
theorem Rect.touches_iff {r s : Rect} : r.touches s = true ↔ ∃ p, r.Mem p ∧ s.Mem p := by
  simp only [Rect.touches, Rect.Mem, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨(max r.x0 s.x0, max r.y0 s.y0), ?_⟩
    simp only [Int.max_def]
    split_ifs <;> omega
  · rintro ⟨p, h⟩
    omega

/-- Touching is symmetric. -/
theorem Rect.touches_comm (r s : Rect) : r.touches s = s.touches r := by
  simp only [Rect.touches]
  exact decide_eq_decide.mpr (by omega)

/-- Two closed rectangles meet along a positive length: they share two different points (their
intersection, a rectangle, then has positive length along one axis, so a shared corner alone
does not count; see `Cslib.Layout.Rect.joins_iff`). -/
def Rect.joins (r s : Rect) : Bool :=
  r.touches s && decide (max r.x0 s.x0 < min r.x1 s.x1 ∨ max r.y0 s.y0 < min r.y1 s.y1)

/-- Rectangles join exactly when they share two different points. -/
theorem Rect.joins_iff {r s : Rect} :
    r.joins s = true ↔ ∃ p q, r.Mem p ∧ s.Mem p ∧ r.Mem q ∧ s.Mem q ∧ p ≠ q := by
  simp only [Rect.joins, Rect.touches, Rect.Mem, Bool.and_eq_true, decide_eq_true_eq,
    lt_min_iff, max_lt_iff]
  constructor
  · rintro ⟨h, hx | hy⟩
    · refine ⟨(max r.x0 s.x0, max r.y0 s.y0), (min r.x1 s.x1, max r.y0 s.y0), ?_⟩
      simp only [Int.max_def, Int.min_def, ne_eq, Prod.mk.injEq]
      split_ifs <;> omega
    · refine ⟨(max r.x0 s.x0, max r.y0 s.y0), (max r.x0 s.x0, min r.y1 s.y1), ?_⟩
      simp only [Int.max_def, Int.min_def, ne_eq, Prod.mk.injEq]
      split_ifs <;> omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩, h1, h2, h3, h4, hne⟩
    simp only [ne_eq, Prod.mk.injEq] at hne
    simp only at h1 h2 h3 h4
    omega

/-- A join is a touch. -/
theorem Rect.touches_of_joins {r s : Rect} (h : r.joins s = true) : r.touches s = true := by
  simp only [Rect.joins, Bool.and_eq_true] at h
  exact h.1

/-- Two closed rectangles overlap with positive area: their intersection has positive width and
positive height (so an edge-only or corner-only abutment does not count, and an inverted rectangle
overlaps nothing). -/
def Rect.overlaps (r s : Rect) : Bool :=
  decide (max r.x0 s.x0 < min r.x1 s.x1 ∧ max r.y0 s.y0 < min r.y1 s.y1)

/-- An overlap is a touch. -/
theorem Rect.touches_of_overlaps {r s : Rect} (h : r.overlaps s = true) : r.touches s = true := by
  simp only [Rect.overlaps, Rect.touches, decide_eq_true_eq, max_lt_iff, lt_min_iff] at h ⊢
  omega

/-- A rectangle on a layer (the layer is a number, as in GDSII). -/
structure LayerRect where
  /-- The layer. -/
  layer : Nat
  /-- The rectangle. -/
  box : Rect
  deriving DecidableEq, Repr

/-- Contact between rectangles on layers: they touch and the layer stack `join` joins their
layers. -/
def LayerRect.contact (join : Nat → Nat → Bool) (a b : LayerRect) : Bool :=
  join a.layer b.layer && a.box.touches b.box

/-- Conducting contact between rectangles on layers: the layer stack `join` joins their layers,
and rectangles on the same layer join along a positive length (`Cslib.Layout.Rect.joins`) while
rectangles on different layers (such as a cut/via and a conducting layer) overlap with positive
area (`Cslib.Layout.Rect.overlaps`). Full via enclosure rules are left to DRC. -/
def LayerRect.link (join : Nat → Nat → Bool) (a b : LayerRect) : Bool :=
  join a.layer b.layer &&
    if a.layer == b.layer then a.box.joins b.box else a.box.overlaps b.box

/-- A conducting contact is a contact. -/
theorem LayerRect.contact_of_link {join : Nat → Nat → Bool} {a b : LayerRect}
    (h : LayerRect.link join a b = true) : LayerRect.contact join a b = true := by
  simp only [LayerRect.link, LayerRect.contact, Bool.and_eq_true] at h ⊢
  refine ⟨h.1, ?_⟩
  split_ifs at h with hlayer
  · exact Rect.touches_of_joins h.2
  · exact Rect.touches_of_overlaps h.2

/-! ### The no-short check by a sweep -/

section Sweep

variable {α : Type} (adj : α → α → Bool) (box : α → Rect)

/-- The no-short check of one shape `p` against the shapes after it: they are scanned while
their left edge is at most `p`'s right edge. -/
def sweepOne (p : α × Nat) : List (α × Nat) → Bool
  | [] => true
  | q :: rest =>
    if (box p.1).x1 < (box q.1).x0 then true
    else (!adj p.1 q.1 || p.2 == q.2) && (!adj q.1 p.1 || p.2 == q.2) && sweepOne p rest

/-- The sweep: the shapes are sorted by their left edge, and each is checked against the later
shapes that start before its right edge. -/
def sweep : List (α × Nat) → Bool
  | [] => true
  | p :: rest => sweepOne adj box p rest && sweep rest

variable {adj box}

private theorem sweepOne_spec {p : α × Nat}
    (hcontact : ∀ a b, adj a b = true → (box a).touches (box b) = true) :
    ∀ rest : List (α × Nat), rest.Pairwise (fun a b => (box a.1).x0 ≤ (box b.1).x0) →
      sweepOne adj box p rest = true →
      ∀ q ∈ rest, (adj p.1 q.1 = true → p.2 = q.2) ∧ (adj q.1 p.1 = true → q.2 = p.2)
  | [], _, _ => by simp
  | q :: rest, hsort, h => by
    simp only [List.pairwise_cons] at hsort
    unfold sweepOne at h
    split_ifs at h with hlt
    · -- every shape from `q` on starts right of `p`'s right edge: no contact
      intro r hr
      have hx : (box p.1).x1 < (box r.1).x0 := by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hlt
        · exact lt_of_lt_of_le hlt (hsort.1 r hr)
      refine ⟨fun ha => ?_, fun ha => ?_⟩
      · have := hcontact _ _ ha
        simp only [Rect.touches, decide_eq_true_eq] at this; omega
      · have := hcontact _ _ ha
        simp only [Rect.touches, decide_eq_true_eq] at this; omega
    · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · refine ⟨fun ha => ?_, fun ha => ?_⟩
        · rcases h1 with h1 | h1
          · simp [h1] at ha
          · exact h1
        · rcases h2 with h2 | h2
          · simp [h2] at ha
          · exact h2.symm
      · exact sweepOne_spec hcontact rest hsort.2 h3 r hr

/-- **The sweep is sound for no-short**: on a list sorted by left edge, if the sweep accepts, no
two shapes in contact carry different labels (contacts being between touching rectangles). -/
theorem noShort_of_sweep
    (hcontact : ∀ a b, adj a b = true → (box a).touches (box b) = true) :
    ∀ {ls : List (α × Nat)}, ls.Pairwise (fun a b => (box a.1).x0 ≤ (box b.1).x0) →
      sweep adj box ls = true → NoShort adj ls
  | [], _, _ => by simp [NoShort]
  | p :: rest, hsort, h => by
    simp only [List.pairwise_cons] at hsort
    simp only [sweep, Bool.and_eq_true] at h
    have h1 := sweepOne_spec hcontact rest hsort.2 h.1
    have ih := noShort_of_sweep hcontact hsort.2 h.2
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (h1 b hb').1 hab
    · exact (h1 a ha').2 hab
    · exact ih a ha' b hb' hab

end Sweep

/-! ### Example: two nets on two metal layers and a via layer -/

/-- Layers `1` and `3` are metals, `2` is the cut between them. -/
private def join (a b : Nat) : Bool := a == b || (a == 2 && b != 2) || (b == 2 && a != 2)

/-- Net `0`: a wire on layer 1, a via, a wire on layer 3. Net `1`: a wire on layer 1 that
crosses under the layer-3 wire without a via. Sorted by left edge. -/
private def toy : List (LayerRect × Nat) :=
  [(⟨1, ⟨0, 0, 10, 2⟩⟩, 0), (⟨1, ⟨5, 4, 20, 6⟩⟩, 1), (⟨2, ⟨8, 0, 10, 2⟩⟩, 0),
    (⟨3, ⟨8, 0, 10, 30⟩⟩, 0)]

private example : NoShort (LayerRect.contact join) toy ∧
    connCheck (LayerRect.link join) [] toy = true := by decide +kernel

private example : toy.Pairwise (fun a b => a.1.box.x0 ≤ b.1.box.x0) ∧
    sweep (LayerRect.contact join) (·.box) toy = true := by decide +kernel

/-- Relabelling the layer-1 wire of net `1` as net `0` breaks `connCheck`: it is not
connected to the rest of net `0`. -/
private example : connCheck (LayerRect.link join) []
    (toy.set 1 (⟨1, ⟨5, 4, 20, 6⟩⟩, 0)) = false := by decide +kernel

/-- Two wires that share only a corner: with one label they are not connected (`connCheck`
fails), and with two labels they are a possible short (`NoShort` fails). -/
private example :
    connCheck (LayerRect.link join) [] [(⟨1, ⟨0, 0, 2, 2⟩⟩, 0), (⟨1, ⟨2, 2, 4, 4⟩⟩, 0)] = false ∧
    ¬ NoShort (LayerRect.contact join) [(⟨1, ⟨0, 0, 2, 2⟩⟩, 0), (⟨1, ⟨2, 2, 4, 4⟩⟩, 1)] := by
  decide +kernel

/-- Boundary cases: an inverted rectangle touches nothing, not even a rectangle around it; two
crossing segments, and a point on an edge, touch but do not join; two squares sharing an edge
join. -/
private example :
    (Rect.touches ⟨5, 5, 1, 1⟩ ⟨0, 0, 10, 10⟩ = false) ∧
      (Rect.touches ⟨1, 0, 1, 2⟩ ⟨0, 1, 2, 1⟩ = true ∧
        Rect.joins ⟨1, 0, 1, 2⟩ ⟨0, 1, 2, 1⟩ = false) ∧
      (Rect.touches ⟨1, 0, 1, 0⟩ ⟨0, 0, 2, 2⟩ = true ∧
        Rect.joins ⟨1, 0, 1, 0⟩ ⟨0, 0, 2, 2⟩ = false) ∧
      Rect.joins ⟨0, 0, 2, 2⟩ ⟨2, 0, 4, 2⟩ = true := by
  decide +kernel

/-- Cross-layer edge abutment (zero overlap area) fails conducting connectivity under both
`connCheck` and `allNetsConnected`, yet is still flagged as a potential short by `NoShort`. -/
private example :
    let s1 : LayerRect := ⟨1, ⟨0, 0, 2, 2⟩⟩
    let sv : LayerRect := ⟨2, ⟨2, 0, 4, 2⟩⟩
    let s3 : LayerRect := ⟨3, ⟨4, 0, 6, 2⟩⟩
    connCheck (LayerRect.link join) [] [(s1, 0), (sv, 0), (s3, 0)] = false ∧
    allNetsConnected (LayerRect.link join) [(s1, 0), (sv, 0), (s3, 0)] = false ∧
    ¬ NoShort (LayerRect.contact join) [(s1, 0), (sv, 1)] := by
  decide +kernel

/-- Order-independent connectivity accepts a bridging via placed after both metal layers while
still rejecting disconnected shapes on the same net. -/
private example :
    let w1 : LayerRect := ⟨1, ⟨0, 0, 10, 2⟩⟩
    let w2 : LayerRect := ⟨3, ⟨8, 0, 10, 10⟩⟩
    let v : LayerRect := ⟨2, ⟨8, 0, 10, 2⟩⟩
    allNetsConnected (LayerRect.link join) [(w1, 0), (w2, 0), (v, 0)] = true ∧
    allNetsConnected (LayerRect.link join) [(w1, 0), (w2, 0)] = false := by
  decide +kernel

end Cslib.Layout
