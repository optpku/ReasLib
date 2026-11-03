/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.KanExtension.Pointwise
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

/-!
@stack 018N

# Finite (co)limit Kan-extension instances

This leaf owns the canonical pointwise Kan-extension instances along truncated-simplex
inclusions in categories with finite limits or finite colimits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe u v

namespace SimplexCategory.Truncated

variable {C : Type u} [Category.{v} C]

namespace inclusion.pointwise.left

end inclusion.pointwise.left

namespace inclusion.pointwise.right

end inclusion.pointwise.right

end SimplexCategory.Truncated
