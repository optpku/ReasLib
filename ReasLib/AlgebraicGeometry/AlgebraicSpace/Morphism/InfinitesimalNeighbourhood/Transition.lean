/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.InfinitesimalNeighbourhood

/-!
# Successor inclusions of infinitesimal neighbourhoods

Successive powers of the defining ideal induce inclusions of infinitesimal
neighbourhoods compatible with the morphisms to the ambient algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.InfinitesimalNeighbourhood

variable {S : Scheme.{u}} {X Z : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hom.InfinitesimalNeighbourhood
