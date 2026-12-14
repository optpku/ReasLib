/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Invariant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.QuotientSheaf

/-!
# Base change of invariant quotient sheaves

The quotient sheaf of an invariant base change is canonically identified with the pullback of
the original quotient sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Limits ConcreteCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end AlgebraicGeometry.AlgebraicSpace.PreRelation
