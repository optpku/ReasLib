/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Topology.ShrinkingLemma

/-!
# Tuplewise shrinkings of open covers

Reusable data and existence statements for shrinking a compact normal open
cover while controlling every fixed finite intersection.
-/

@[expose] public section

open Set TopologicalSpace

universe u v w z

namespace TopologicalSpace

variable {X : Type u} [TopologicalSpace X] {ι : Type v}

/-- Lemma 5.13.5 (`09UW`) companion predicate: a tuplewise shrinking refinement
covers the ambient space, has closures inside the labelled original members,
and subordinates every realized tuple intersection to a prescribed open family. -/
@[stacks 09UW "tuplewise shrinking refinement predicate"]
structure IsTuplewiseShrinkingRefinement
    (U : ι → Opens X) (p : ℕ)
    {κ : (Fin (p + 1) → ι) → Type w}
    (W : ∀ s : Fin (p + 1) → ι, κ s → Opens X)
    {J : Type z} (V : J → Opens X) (α : J → ι) : Prop where
  /-- The refined family covers the ambient space. -/
  isOpenCover : IsOpenCover V
  /-- Each refined member has closure inside its labelled original member. -/
  closure_subset (j : J) : closure (V j) ⊆ (U (α j) : Set X)
  /-- A realized tuple intersection is empty or lies in one prescribed member. -/
  tuplewise_subordinate (jTuple : Fin (p + 1) → J) :
    (⋂ a : Fin (p + 1), (V (jTuple a) : Set X)) = ∅ ∨
      ∃ k : κ (fun a ↦ α (jTuple a)),
        (⋂ a : Fin (p + 1), (V (jTuple a) : Set X)) ⊆
          W (fun a ↦ α (jTuple a)) k

namespace IsOpenCover

section

variable [CompactSpace X] [NormalSpace X]

end

end IsOpenCover

end TopologicalSpace
