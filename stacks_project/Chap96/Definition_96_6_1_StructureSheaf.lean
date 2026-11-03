/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.StructureSheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology
public import stacks_project.Chap94.Definition_94_12_1_Representable

/-!
# Structure sheaf of a category fibred in groupoids

A category fibred in groupoids over `(Sch/S)_fppf` inherits the big fppf structure
sheaf by precomposition with the projection. This is the Stacks inverse image
`𝒪_X = p⁻¹ 𝒪`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

#check (AlgebraicGeometry.GroupoidsOver.inheritedFppfTopology :
  ∀ {S : Scheme.{u}} (X : GroupoidsOver S), GrothendieckTopology X.total)

#check (AlgebraicGeometry.GroupoidsOver.inheritedFppfTopology_eq :
  ∀ (X : GroupoidsOver S),
    inheritedFppfTopology X = X.p.inheritedTopology (Scheme.fppfTopology.over S))

end AlgebraicGeometry.GroupoidsOver
