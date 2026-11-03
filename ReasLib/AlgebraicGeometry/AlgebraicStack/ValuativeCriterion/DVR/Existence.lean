/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion

/-!
# DVR existence after dominating extensions for algebraic stacks

A morphism of algebraic stacks may satisfy existence in the valuative criterion
after replacing a discrete valuation ring by a dominating valuation ring.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace ValuativeCriterion.DVR.ExistsExtension

end ValuativeCriterion.DVR.ExistsExtension

end AlgebraicGeometry.AlgebraicStack
