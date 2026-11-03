/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.SumSquaresConic.RealModel
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Example 55.15.1: the conic T₁² + T₂² = πT₀² over real power series is the unique
minimal regular model of its generic fibre, with its given generic-fibre marking. -/

#check (AlgebraicGeometry.SumSquaresConic.equation :
  ∀ (R : Type u) [CommRing R], R → MvPolynomial (Fin 3) R)

#check (PowerSeries.map_X (algebraMap ℝ ℂ) :
  PowerSeries.map (algebraMap ℝ ℂ) PowerSeries.X = PowerSeries.X)

#check (AlgebraicGeometry.SumSquaresConic.complexFactorization :
  (MvPolynomial.X 1 : MvPolynomial (Fin 3) (PowerSeries ℂ)) ^ 2 +
      MvPolynomial.X 2 ^ 2 =
    (MvPolynomial.X 1 + MvPolynomial.C (PowerSeries.C Complex.I) * MvPolynomial.X 2) *
      (MvPolynomial.X 1 - MvPolynomial.C (PowerSeries.C Complex.I) * MvPolynomial.X 2))

