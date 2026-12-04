/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Monoidal.Functor
public import ReasLib.AlgebraicGeometry.ChowMotive.Duality
public import ReasLib.AlgebraicGeometry.ChowMotive.Functor
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory
public import ReasLib.AlgebraicGeometry.Correspondence.GradedCategory.Linear
public import ReasLib.AlgebraicGeometry.WeilCohomology.Classical
public import ReasLib.AlgebraicGeometry.WeilCohomology.SmoothProjective
public import ReasLib.CategoryTheory.GradedObject.Instances
public import ReasLib.CategoryTheory.GradedObject.KoszulBraiding

/-!
# Imports for classical motivic realization

This module re-exports the classical Weil cohomology context, graded linear
correspondences, and the functoriality and duality interfaces for Chow motives.
It also exposes the monoidal structure on graded modules with Koszul signs
for the target of realization.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w y z

namespace WeilCohomology.ClassicalTheory

open AlgebraicGeometry.Correspondence
open GradedObject.Monoidal

end WeilCohomology.ClassicalTheory
