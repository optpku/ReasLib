/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.TopCat.Subset
public import ReasLib.Topology.CompactOpen.Intersection

/-!
# Restricting a compact open to a complement

For a compact open `U` and a subset `E`, `sdiffOpen` gives the open subset
of the complement `Eᶜ` obtained by restricting `U` along the inclusion.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory CategoryTheory.Limits Set TopologicalSpace Topology

variable {X : Type u} [TopologicalSpace X]

namespace TopCat

variable {Y : TopCat.{u}}

end TopCat

namespace TopologicalSpace.CompactOpens

/-- A compact open `U` determines the open subset `U \ E` of the fixed complement subspace
`Eᶜ`. -/
@[stacks 0A3D "compact-open difference in the fixed complement"]
def sdiffOpen (U : CompactOpens X) (E : Set X) :
    Opens (TopCat.subsetSpace (X := TopCat.of X) Eᶜ) :=
  ⟨(fun x : (Eᶜ : Set X) ↦ x.1) ⁻¹' (U : Set X),
    U.isOpen.preimage continuous_subtype_val⟩

end TopologicalSpace.CompactOpens

namespace TopologicalSpace.CompactOpenFamily

end TopologicalSpace.CompactOpenFamily

namespace IsCompactOpenDirectedIntersection

end IsCompactOpenDirectedIntersection

namespace IsCompactOpenDirectedIntersection

end IsCompactOpenDirectedIntersection
