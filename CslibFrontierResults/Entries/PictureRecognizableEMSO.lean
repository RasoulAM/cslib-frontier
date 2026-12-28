/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)

import CslibFrontierResults.Registry
import CslibFrontier.Computability.Languages.Picture.EMSO

/-! # Giammarresi–Restivo–Seibert–Thomas: tiling-recognizable picture languages equal EMSO -/

register_result "giammarresi-restivo-picture-rec-emso" where
  title := "Giammarresi–Restivo–Seibert–Thomas: tiling-recognizable picture languages equal \
    existential MSO (REC = EMSO)"
  topic := "descriptive complexity"
  sources := [
    { paper := GiammarresiRestivo1997,
      theorem := "Theorem 8.2",
      locator := "§8.2 (pp. 215–267; Springer chapter DOI 10.1007/978-3-642-59126-6_4)" },
    { paper := GiammarresiRestivoSeibertThomas1996,
      theorem := unverified,
      locator := unverified }
  ]
  theorems := [
    Cslib.Picture.isRecognizable_iff_emsoDefinable,
    Cslib.Picture.EMSODefinable.isRecognizable,
    Cslib.Picture.FODefinable.isRecognizable
  ]
  corollaries := [
    Cslib.Picture.IsRecognizable.emsoDefinable
  ]
  review := .recorded
  reviewNote := "AI primary-source check blocked (source unavailable; not yet verified): neither \
    GiammarresiRestivo1997 (Springer DOI 10.1007/978-3-642-59126-6_4, closed access) nor \
    GiammarresiRestivoSeibertThomas1996 (Information and Computation 125(1):32-45, ScienceDirect \
    HTTP 403) could be retrieved to verify Theorem 8.2 and the exact empty-picture convention \
    directly. Internal inspection of Picture/Basic.lean, Picture/Logic.lean, and Picture/EMSO.lean \
    found no Lean defects or vacuity."
  scope := "Finite rectangular pictures over a finite alphabet α (Picture α, enforcing \
    empty_iff : rows = 0 ↔ cols = 0 so Σ^{**} = Σ^{++} ∪ {Λ} has positive rectangles plus the \
    unique 0 × 0 empty picture Picture.empty α), with bordered 2 × 2 local tiles over Option Γ \
    (none = #), letter-to-letter projections (TilingSystem, IsRecognizable), and monadic \
    existential second-order logic (Cslib.Logic.ESO.Sentence with IsMonadic) over the picture \
    signature {S₁, S₂, (P_a)_{a ∈ α}} (vertical and horizontal successors and letter predicates). \
    The empty picture Λ has empty position domain and tile set {Tile.allBorder}, with \
    localLanguage {Tile.allBorder} = {Picture.empty α}. The direction REC ⊆ EMSO (Picture.Logic) \
    holds without finiteness of α; the converse EMSO ⊆ REC (Picture.EMSO) requires [Finite α] and \
    uses Threshold Hanf locality on bounded-ball grids with local view-propagation and 2D \
    prefix-sum tiles."
