/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExceptionalDivisor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.IdealStalk

/-!
# Affine charts of blowups

This file defines the canonical affine chart of a chosen blowup associated to an element of the
center ideal on an affine open and characterizes its points using the exceptional divisor.
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

variable {X : Scheme.{u}} {I : X.IdealSheafData}

namespace Blowup

end Blowup

end

end AlgebraicGeometry
