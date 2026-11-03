/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.Factorization

/-!
# DVR existence after dominating extensions along a morphism of algebraic stacks

A morphism of algebraic stacks satisfies existence in the valuative criterion
along a second morphism when every DVR valuative 2-square whose generic
1-morphism factors through that morphism admits a dominating valuation-ring
extension with a nonempty dotted-arrow category.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace ValuativeCriterion.DVR.Along

end ValuativeCriterion.DVR.Along

end AlgebraicGeometry.AlgebraicStack
