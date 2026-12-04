/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.Intersection.Completed
public import ReasLib.AlgebraicGeometry.BivariantClass.Gysin.Graph

/-!
# Completed Chow groups and graph Gysin maps

This module re-exports the intersection theory of dimension-completed Chow
groups of smooth schemes over a field, together with the graph construction
for Gysin maps. The graph module uses the factorization of a morphism through
its graph in the product to package its Gysin action on total Chow homology.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

variable {k : Type u} [Field k] {X Y : SchemeOverField k}
    [Smooth X.hom] [Smooth Y.hom]

end AlgebraicGeometry.ChowGroup
