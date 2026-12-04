/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.CurveDegree
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LinearSubsystem
public import ReasLib.AlgebraicGeometry.Scheme.LinearSeries

/-!
# Linear series associated to divisors

This module collects the interfaces for degrees of effective Cartier divisors on proper curves,
linear subsystems of divisors, and linear series on schemes over a field. The degree interface
relates the finite subscheme cut out by an effective Cartier divisor to its associated invertible
sheaf. The linear series imports bring together global sections, finite-dimensional linear
algebra, and duality.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.LinearSeries

open Scheme Scheme.IdealSheafData

end AlgebraicGeometry.LinearSeries
