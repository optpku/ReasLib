/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Directed intersections of compact open subspaces

This module owns the topology- and category-theory-only presentation of a subset as a nonempty
downward-directed intersection of compact open subsets. Spectrality is deliberately absent: it is
added by `ReasLib.Topology.Spectral.CompactOpenIntersection`.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X]

/-- A nonempty downward-directed family of compact open subsets whose intersection is `W`. -/
@[stacks 0A31 "compact-open directed intersections"]
structure IsCompactOpenDirectedIntersection
    (W : Set X) (S : Set (CompactOpens X)) : Prop where
  /-- The family of stages is nonempty. -/
  nonempty : S.Nonempty
  /-- The displayed subset is the intersection of all stages. -/
  eq_iInter : W = ⋂ U ∈ S, (U : Set X)
  /-- Any two stages admit a common smaller stage in the family. -/
  directed : DirectedOn (· ≥ ·) S

namespace IsCompactOpenDirectedIntersection

end IsCompactOpenDirectedIntersection

namespace IsCompactOpenDirectedIntersection

end IsCompactOpenDirectedIntersection
