/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.Uniqueness.Representable
import StacksCheckRecall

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

/- Lemma 101.39.9: Let `f : X ⟶ Y` be a morphism of algebraic stacks which is
representable by algebraic spaces. Then `f` satisfies the uniqueness part of
the valuative criterion if and only if for every scheme `T` and morphism
`T ⟶ Y` the morphism `X ×_Y T ⟶ T` satisfies the uniqueness part of the
valuative criterion as a morphism of algebraic spaces. -/

end Uniqueness
end ValuativeCriterion
end AlgebraicGeometry.AlgebraicStack
