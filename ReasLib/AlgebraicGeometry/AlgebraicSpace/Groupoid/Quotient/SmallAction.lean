/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.SmallStructureMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Smooth

/-!
# Small quotient stacks and action groupoids

This module re-exports the construction of the groupoid associated to an action
of a group algebraic space and the canonical structure morphism from a small
quotient stack to the stack associated to its base algebraic space. It also
exposes the algebraicity of groupoid quotients and smoothness of morphisms
of algebraic stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open GroupoidAlgebraicSpace GroupAlgebraicSpace
open scoped Bicategory

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient

end AlgebraicGeometry.GroupoidAlgebraicSpace.SmallQuotient

namespace AlgebraicGeometry.AlgebraicStack.Smooth

end AlgebraicGeometry.AlgebraicStack.Smooth
