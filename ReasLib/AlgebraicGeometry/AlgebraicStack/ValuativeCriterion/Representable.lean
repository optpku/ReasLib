/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property

/-!
# Valuative criteria and representable morphisms

This module collects the existence part of the valuative criterion for
algebraic stacks and the existence and uniqueness criteria for algebraic
spaces. It also exports the framework for testing morphism properties on the
algebraic spaces representing base changes to schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack
namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence
end AlgebraicGeometry.AlgebraicStack
