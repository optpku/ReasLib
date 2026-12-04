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
public import ReasLib.AlgebraicGeometry.WeilCohomology.SchemeClassical
public import ReasLib.CategoryTheory.GradedObject.Instances
public import ReasLib.CategoryTheory.GradedObject.KoszulBraiding

/-!
# Imports for motivic realizations of classical Weil cohomology

This module gathers the imports for Chow motive duality and functoriality,
linear categories of graded correspondences, and classical Weil cohomology.
It also re-exports monoidal functors and the tensor structure on graded modules,
where the Koszul braiding swaps homogeneous factors of degrees `p` and `q`
with sign `(-1)^(p*q)`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u v w y z

namespace WeilCohomology.SchemeClassicalTheory

open AlgebraicGeometry.Correspondence
open GradedObject.Monoidal

end WeilCohomology.SchemeClassicalTheory
