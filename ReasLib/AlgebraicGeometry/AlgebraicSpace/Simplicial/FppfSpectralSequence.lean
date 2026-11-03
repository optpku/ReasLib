/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.Cohomology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.FppfHypercovering
public import ReasLib.CategoryTheory.Homology.SpectralSequence.Abutment

/-!
# Étale cohomology spectral sequences for fppf hypercoverings

An fppf hypercovering of an algebraic space gives a first-quadrant spectral
sequence from the étale cohomology of its stages to the étale cohomology of
its augmentation target, functorially in abelian coefficient sheaves.
-/

@[expose] public section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Functor
open scoped Simplicial

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial
