/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.PlaneCurve.Normalization
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic

/-!
# Rational plane curves

The family of homogeneous plane forms `X 1 ^ (n + 1) - X 0 ^ n * X 2` has
standard affine equation `X 0 ^ (n + 1) - X 1` and gives a genus-zero
normalization.
-/

@[expose] public section

open AlgebraicGeometry MvPolynomial

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.PlaneCurve

/-- The homogeneous plane form `X 1 ^ (n + 1) - X 0 ^ n * X 2`. -/
def rationalForm (k : Type u) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin 3) k :=
  X 1 ^ (n + 1) - X 0 ^ n * X 2

/-- The defining formula for `rationalForm`. -/
theorem rationalForm_eq (k : Type u) [CommRing k] (n : ℕ) :
    rationalForm k n = X 1 ^ (n + 1) - X 0 ^ n * X 2 := rfl

end AlgebraicGeometry.ProjectiveSpace.PlaneCurve
