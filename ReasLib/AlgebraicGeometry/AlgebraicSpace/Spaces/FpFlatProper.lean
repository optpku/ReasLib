/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.CategoryTheory.Fibered.StronglyCartesianSubcategory
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces

/-!
# Finite-type and fp-flat-proper groupoids of algebraic spaces

The primed categories `Spaces'_ft` and `Spaces'_{fp, flat, proper}` of algebraic
spaces over schemes over a base, with morphisms the cartesian squares.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace FpFlatProper

end FpFlatProper

namespace Spaces

/-- Objects of `Spaces S` whose structure morphism is of finite type. -/
def finiteType (S : Scheme.{u}) : ObjectProperty (Spaces S) :=
  fun P ↦ FiniteType P.hom

namespace FtGroupoids

end FtGroupoids

namespace FpFlatProperGroupoids

end FpFlatProperGroupoids

end Spaces

end AlgebraicGeometry.AlgebraicSpace

