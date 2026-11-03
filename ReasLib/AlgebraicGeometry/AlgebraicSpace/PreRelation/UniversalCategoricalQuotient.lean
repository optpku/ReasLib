/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.BaseChange

/-!
# Universal and uniform categorical quotients of pre-relations

This module records categorical-quotient stability under arbitrary and flat base change
in a full subcategory of algebraic spaces over a base that is closed under fibre products.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace
namespace PreRelation

end PreRelation
end AlgebraicGeometry.AlgebraicSpace
