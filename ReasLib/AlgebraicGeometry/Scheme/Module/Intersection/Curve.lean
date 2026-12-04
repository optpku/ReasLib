/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.SmoothSurface
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.Number

/-!
# Curves on smooth surfaces and intersection numbers

This module collects the public imports for treating curves on smooth surfaces
as effective Cartier divisors. The imports cover the ideal-sheaf presentation
of effective Cartier divisors and the numerical-polynomial and finite-difference
formulations of intersection numbers for invertible modules on closed subschemes
proper over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.Intersection

end AlgebraicGeometry.Scheme.Modules.Intersection
