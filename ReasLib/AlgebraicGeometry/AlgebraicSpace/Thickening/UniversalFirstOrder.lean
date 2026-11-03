/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.FirstOrder
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine

/-!
# Universal first-order thickenings of algebraic spaces

A first-order thickening of algebraic spaces over a base is universal when every
compatible solid map from another first-order thickening over the same base
extends uniquely to a morphism of thickenings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsUniversalFirstOrder

end IsUniversalFirstOrder

end AlgebraicGeometry.AlgebraicSpace
