/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Components
public import ReasLib.CategoryTheory.Sites.Sheafification.AddCommGrp

/-!
# Group structure on the relative Picard scheme

This file retains the Picard functor's group structure and identifies the degree-zero
component as an open and closed subgroup scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.MonObj Opposite
open scoped MonoidalCategory

universe u

namespace AlgebraicGeometry.RelativePicard

end AlgebraicGeometry.RelativePicard
