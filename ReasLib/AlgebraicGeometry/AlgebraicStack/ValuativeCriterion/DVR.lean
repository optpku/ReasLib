/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Construction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.Uniqueness

/-!
# DVR uniqueness for morphisms of algebraic stacks

A morphism of algebraic stacks satisfies uniqueness on discrete valuation rings
when every DVR valuative 2-square has a thin dotted-arrow category with at most
one isomorphism class.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace ValuativeCriterion.DVR.Uniqueness

end ValuativeCriterion.DVR.Uniqueness

end AlgebraicGeometry.AlgebraicStack
