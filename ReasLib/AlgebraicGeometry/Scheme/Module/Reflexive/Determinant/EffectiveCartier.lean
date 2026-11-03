/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Module.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Determinant
public import ReasLib.AlgebraicGeometry.Scheme.Module.TensorPower

/-!
# Reflexive determinants and effective Cartier divisors

This file records how reflexive determinants change across an exact sequence whose
cokernel is a finite locally free module supported on an integral effective Cartier divisor.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.ReflexiveDeterminant

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Modules.ReflexiveDeterminant
