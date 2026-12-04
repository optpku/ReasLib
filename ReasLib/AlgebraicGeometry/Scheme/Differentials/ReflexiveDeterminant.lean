/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.ExteriorPower.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Reflexive.Determinant

/-!
# Relative differential forms and reflexive determinants

This module re-exports base change for the exterior powers of relative Kähler differentials
and the theory of reflexive determinants of coherent modules. The determinant is formed by
taking the reflexive hull of the exterior power in the rank of the module.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDifferentials

end AlgebraicGeometry.Scheme.RelativeDifferentials
