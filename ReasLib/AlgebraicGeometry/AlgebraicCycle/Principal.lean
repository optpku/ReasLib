/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal

@[expose] public section

open AlgebraicGeometry Order

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicCycle

variable (X : Scheme.{u}) [IsLocallyNoetherian X] [IsIntegral X]

end AlgebraicGeometry.AlgebraicCycle
