/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.DottedArrow.Construction
public import ReasLib.RingTheory.Valuation.Extension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeSquare

/-!
# Existence part of the valuative criterion for algebraic stacks

A morphism of algebraic stacks satisfies the existence part of the valuative
criterion when every solid 2-commutative valuative square admits a dominating
extension of valuation rings together with a dotted arrow of the induced outer
rectangle.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace ValuativeCommSq

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   {f : X ⟶ Y}

namespace Extension

end Extension

end ValuativeCommSq

namespace ValuativeCriterion.Existence

end ValuativeCriterion.Existence

end AlgebraicGeometry.AlgebraicStack
