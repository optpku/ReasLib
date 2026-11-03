/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.Uniqueness
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion

/-!
# Valuative criterion for properness of algebraic stacks

A finite-type quasi-separated morphism of algebraic stacks is proper if and
only if it satisfies both the uniqueness and existence parts of the valuative
criterion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Proper

end AlgebraicGeometry.AlgebraicStack.Proper
