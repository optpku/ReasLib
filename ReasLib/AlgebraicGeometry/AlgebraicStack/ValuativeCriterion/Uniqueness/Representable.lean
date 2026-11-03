/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.Uniqueness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property

/-!
# Uniqueness for representable morphisms of algebraic stacks

A morphism of algebraic stacks representable by algebraic spaces satisfies the
uniqueness part of the valuative criterion if and only if every scheme-slice
representing morphism of algebraic spaces does.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory
open AlgebraicSpace.ValuativeCriterion renaming Uniqueness → SpaceUniqueness

universe u

namespace AlgebraicGeometry.AlgebraicStack
namespace ValuativeCriterion
namespace Uniqueness

end Uniqueness
end ValuativeCriterion
end AlgebraicGeometry.AlgebraicStack
