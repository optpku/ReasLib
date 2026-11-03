/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.SmoothPresentation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Flat

/-!
# Flat morphisms of algebraic stacks

Flatness is characterized by smooth algebraic-space presentation squares with
surjective source atlas and flat top arrow. For morphisms representable by
algebraic spaces, it agrees with representable flatness.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Flat

end Flat

end AlgebraicGeometry.AlgebraicStack
