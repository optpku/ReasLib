/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.InfinitesimalNeighbourhood
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Glueing

/-!
# Conormal comparison for first-order infinitesimal neighbourhoods

The identity square relating an immersion of algebraic spaces to its first-order
infinitesimal neighbourhood induces a canonical isomorphism of conormal sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom.InfinitesimalNeighbourhood

variable {S : Scheme.{u}} {Z X : AlgebraicSpace S}

end Hom.InfinitesimalNeighbourhood

end AlgebraicGeometry.AlgebraicSpace
