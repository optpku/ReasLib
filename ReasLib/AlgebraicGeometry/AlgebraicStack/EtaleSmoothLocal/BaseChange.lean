/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.EtaleSmoothLocal
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation.Pullback

/-!
# Base change of étale-smooth-local-on-source-and-target morphisms of algebraic stacks

If a morphism property of algebraic spaces is étale-smooth local on the
source-and-target and stable under base change, then the lift of that
property to DM morphisms of algebraic stacks is stable under arbitrary
base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace hasEtaleSmoothLocalAtSourceAndTarget

end hasEtaleSmoothLocalAtSourceAndTarget

end AlgebraicGeometry.AlgebraicStack
