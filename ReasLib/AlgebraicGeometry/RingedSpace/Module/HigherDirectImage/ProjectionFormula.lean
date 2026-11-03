/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.HigherDirectImage
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.FiniteFreeRetract.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Dualizable
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree.Injective
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Tensor.Exact
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived.ProjectionFormula

/-!
# Projection Formula for Higher Direct Images

The classical degreewise statement is exposed through a canonical natural transformation,
its invertibility, and the resulting natural isomorphism.  The construction specializes the
categorical projection formula for ordinary right derived functors.
-/

@[expose] public section

open AlgebraicGeometry.RingedSpace.Hom

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Hom.HigherDirectImage

end AlgebraicGeometry.RingedSpace.Hom.HigherDirectImage
