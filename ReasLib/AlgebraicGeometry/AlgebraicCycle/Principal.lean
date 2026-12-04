/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal

/-!
# Algebraic cycles and principal Weil divisors

This module reexports algebraic cycles, represented by locally finitely
supported coefficient functions on scheme points, and the principal Weil
divisor interface for locally Noetherian integral schemes. The latter
expresses the coefficient of a nonzero rational function at each prime
divisor by its order of vanishing at the generic point.
-/

@[expose] public section

open AlgebraicGeometry Order

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable (X : Scheme.{u}) [IsLocallyNoetherian X] [IsIntegral X]

end AlgebraicGeometry.AlgebraicCycle
