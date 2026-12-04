/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Quotient.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Action.Trivial

/-!
# Classifying stacks of group algebraic spaces

This module brings together the quotient-stack setup for actions of group algebraic spaces
and the trivial action on the terminal algebraic space over the base. The quotient of that
trivial action is the classifying stack of the group, which parametrizes its torsors.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.GroupAlgebraicSpace
open AlgebraicGeometry.QuotientStack

universe u

namespace AlgebraicGeometry.GroupAlgebraicSpace.Classifying

end AlgebraicGeometry.GroupAlgebraicSpace.Classifying
