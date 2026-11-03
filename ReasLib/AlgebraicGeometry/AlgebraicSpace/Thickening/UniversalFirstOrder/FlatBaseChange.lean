/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseChange

/-!
# Flat base change of universal first-order thickenings of algebraic spaces

If a fibre product square of algebraic spaces has formally unramified horizontal
arrows and a flat ambient morphism, the canonical comparison of universal
first-order thickenings is flat and the associated conormal comparison is an
isomorphism.
-/

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry (Scheme)
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder

end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
