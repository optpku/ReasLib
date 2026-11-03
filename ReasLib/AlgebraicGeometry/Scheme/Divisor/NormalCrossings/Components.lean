/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent.Intersection
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.NormalCrossings
public import ReasLib.AlgebraicGeometry.Scheme.Regular

/-!
# Components of strict normal crossings divisors

This module characterizes strict normal crossings divisors through their reduced components and
the regularity and codimension of finite nonempty component intersections.
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

namespace IsStrictNormalCrossingsDivisor

end IsStrictNormalCrossingsDivisor

end AlgebraicGeometry
