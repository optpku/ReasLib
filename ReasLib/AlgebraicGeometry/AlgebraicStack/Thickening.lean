/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Surjective
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Immersion

/-!
# Thickenings of algebraic stacks

A morphism of algebraic stacks is a thickening when it is a closed immersion
and surjective on associated points, so the source is a closed substack whose
associated point space agrees with the target.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace IsThickening

end IsThickening

end AlgebraicGeometry.AlgebraicStack
