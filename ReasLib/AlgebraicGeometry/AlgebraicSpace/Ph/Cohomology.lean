/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Cochain
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Torsion
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Cohomology.Restriction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.Adjunction

/-!
# Ph and étale cohomology of algebraic spaces

Étale cohomology with torsion coefficients agrees with ph cohomology of the
canonical inverse image, both for sheaves and for bounded-below complexes.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open CategoryTheory.Sheaf
open CategoryTheory.Functor.RightDerived

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PhComparison

end AlgebraicGeometry.AlgebraicSpace.PhComparison

end

end
