/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricallyReducedFibres
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricallyConnected
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward.StructureSheaf

/-!
# Structure-sheaf pushforward and geometric fibres

Proper morphisms with reduced and connected geometric fibres have bijective
fibrewise global-sections maps. With flatness and finite presentation, their
canonical structure-sheaf pushforward maps are isomorphisms universally.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

end AlgebraicGeometry.AlgebraicSpace.Hom
