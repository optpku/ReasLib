/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing

/-!
# Pushout gluing of algebraic spaces

This module re-exports the setup for gluing algebraic spaces over a thickening–affine
pushout `Y ⨿_X X'`. The gluing problem relates spaces over the pushout to pairs of spaces
over `Y` and `X'` whose pullbacks to `X` are identified.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing

end AlgebraicGeometry.AlgebraicSpace.Pushout.Gluing
