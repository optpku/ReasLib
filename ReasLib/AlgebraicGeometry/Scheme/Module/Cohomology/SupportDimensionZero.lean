/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.EulerCharacteristic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.SupportDimensionZero
public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Stalk.OverSpec

/-!
# Cohomology of coherent modules with zero-dimensional support

This file records global generation, stalk decomposition, cohomology vanishing, and Euler
characteristic formulas for coherent modules with zero-dimensional support on schemes proper over
a field.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.SupportDimensionZero

variable {k : Type u} [Field k]
variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.SupportDimensionZero
