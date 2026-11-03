/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleCartesianDerived
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfDescent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfCohomologicalDescent

/-! # Bounded-below cartesian derived descent for fppf hypercoverings

Total étale inverse image along an fppf hypercovering identifies the bounded-below
derived category on the base with objects having cartesian cohomology on the
simplicial algebraic space. Its quasi-inverse is total étale derived direct image.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleDerived

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (Functor.const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial.EtaleDerived
