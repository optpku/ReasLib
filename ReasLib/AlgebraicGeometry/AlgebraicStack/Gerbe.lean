/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.GerbeMorphism
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Basic

/-!
# Gerbes of algebraic stacks

A morphism of algebraic stacks is a gerbe over its target when it is a gerbe
morphism of categories fibred in groupoids on the big fppf site. An algebraic
stack is a gerbe when it is a gerbe over some algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids.Hom
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Gerbe

end Gerbe

namespace IsGerbe

end IsGerbe

end AlgebraicGeometry.AlgebraicStack
