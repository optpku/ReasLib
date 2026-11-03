/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.PullbackStalk
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.TorDimension.Stalk
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition.ExactFirst

/-!
# Derived pullback on stalks

This module identifies the stalk of a derived pullback with derived extension of scalars
between the corresponding stalk rings.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor.LeftDerived.Homotopy.Composition

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.modulePullbackDerived.Stalk

variable {Y Z : RingedSpace.{u}} (p : Y ⟶ Z) (y : Y)

end AlgebraicGeometry.RingedSpace.modulePullbackDerived.Stalk

end
