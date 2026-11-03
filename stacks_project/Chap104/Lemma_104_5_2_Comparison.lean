/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Derived.EtaleFppf
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient.Factorization.Exact
public import stacks_project.Chap103.Proposition_103_8_1
public import stacks_project.Chap104.Definition_104_5_1_DerivedQCoh

/-! # Étale–fppf comparison compatibility checks

The comparison API is owned by the module and derived-category mathematical owners.
The prerequisite exports remain available to existing consumers.
-/

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack AlgebraicGeometry.GroupoidsOver CategoryTheory
open CategoryTheory.ObjectProperty RingedSite.Hom

universe u

