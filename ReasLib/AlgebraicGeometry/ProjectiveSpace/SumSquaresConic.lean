/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.IdealClosure
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber

/-!
# Equation of a sum-of-squares conic

Over a commutative ring `R`, `SumSquaresConic.equation` is the homogeneous
quadratic `T₁² + T₂² - π T₀²` with parameter `π : R`. On the chart
`T₀ = 1`, its vanishing equation is `T₁² + T₂² = π`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SumSquaresConic

variable (R : Type u) [CommRing R] (π : R)

/-- The homogeneous equation `T₁ ^ 2 + T₂ ^ 2 - π * T₀ ^ 2`. -/
def equation : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 -
    MvPolynomial.C π * MvPolynomial.X 0 ^ 2

end AlgebraicGeometry.SumSquaresConic
