/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.BaseChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Differentials.Transitivity
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Relative differentials of a fiber product

The relative differentials of a fiber product are canonically the direct sum of the pullbacks
of the relative differentials of its two factors.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials.Product

variable {X Y S : Scheme.{u}}

end AlgebraicGeometry.Scheme.RelativeDifferentials.Product
