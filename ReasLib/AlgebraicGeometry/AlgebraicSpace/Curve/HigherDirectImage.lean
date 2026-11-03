/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.GeometricallyReducedConnected
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Curve.H0Dim1
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.CohomologyBaseChange.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.Cohomology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pullback.StructureSheaf

/-!
# Higher direct images of the structure sheaf on curves

The first higher direct image is degree-one cohomology of the unbounded derived
pushforward. For curve families with universally trivial structure-sheaf
pushforward and one-dimensional fibres, it is finite locally free and its
canonical comparison is invertible under arbitrary base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.Curves

namespace HigherDirectImageOne

end HigherDirectImageOne

end AlgebraicGeometry.AlgebraicSpace.Spaces.Curves
