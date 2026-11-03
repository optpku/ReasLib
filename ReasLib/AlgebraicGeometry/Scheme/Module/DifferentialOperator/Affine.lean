/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DifferentialOperator.Localization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.DifferentialOperator
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Differential operators on affine schemes

Taking sections on the top open of an affine scheme sends relative differential operators
between module sheaves to differential operators between their modules of global sections.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineDifferentialOperator

variable {R A : CommRingCat.{u}}

end AlgebraicGeometry.Scheme.Modules.AffineDifferentialOperator
