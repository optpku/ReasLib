/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.SpacesPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.QCoh.Category

/-!
# Modules and cohomology on simplicial algebraic spaces

This module re-exports the framework for pulling back module sheaves on algebraic spaces and
studying their cohomology via derived global sections on ringed topoi. It also brings into scope
the full subcategory of quasi-coherent modules on the spaces-étale total site of a simplicial
algebraic space.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open Functor
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial
