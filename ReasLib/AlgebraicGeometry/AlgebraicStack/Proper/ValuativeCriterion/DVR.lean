/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeCriterion.DVR.Factorization

/-!
# Refined Noetherian DVR valuative criterion for properness of algebraic stacks

A finite-type separated morphism of algebraic stacks into a locally Noetherian
target is proper as soon as every DVR valuative 2-square whose generic
1-morphism factors through a dense finite-type morphism admits a dominating
valuation-ring extension with a nonempty dotted-arrow category.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

open ValuativeCriterion.DVR.Along

namespace Proper

end Proper

end AlgebraicGeometry.AlgebraicStack
