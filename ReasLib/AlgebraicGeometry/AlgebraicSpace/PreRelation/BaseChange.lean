/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.CategoricalQuotient
public import ReasLib.CategoryTheory.Limits.Shapes.Cofork.BaseChange

/-!
# Base change of pre-relations

This module records the base change of an invariant pre-relation along a morphism of
targets.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

namespace IsPreEquivalence

end IsPreEquivalence

end PreRelation
end AlgebraicGeometry.AlgebraicSpace
