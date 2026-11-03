/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Map
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.RegularSection.Tensor
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory SheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.IsExceptionalCurveFirstKind

variable {X : Scheme.{u}} [IsNoetherian X]

end AlgebraicGeometry.IsExceptionalCurveFirstKind
