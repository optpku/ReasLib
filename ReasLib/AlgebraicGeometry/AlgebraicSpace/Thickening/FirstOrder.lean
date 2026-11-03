/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IdealQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening

/-!
# First-order thickenings of algebraic spaces

A morphism of algebraic spaces is a first-order thickening when it is a closed
immersion whose associated ideal sheaf has square zero, in the sense that the
ideal-sheaf action of `I` on itself vanishes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsFirstOrderThickening

end IsFirstOrderThickening

end AlgebraicGeometry.AlgebraicSpace
