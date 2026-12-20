/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.ComplexConic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Gluing
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.Basic

/-!
# An explicit isomorphism `ℙ¹_ℂ ≅` the Fermat plane conic

This module constructs both legs of the isomorphism. The forward map is the degree-two
parametrization `[s : t] ↦ [s ^ 2 - t ^ 2 : -I * (s ^ 2 + t ^ 2) : 2 * s * t]`, glued from the
two standard affine charts of `ℙ¹_ℂ`. The inverse is glued from the two degree-one projections
`(X 0 + I * X 1, X 2)` and `(X 2, -X 0 + I * X 1)`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.ComplexConic

/-- The degree-two parametrization of the Fermat conic by homogeneous coordinates on `ℙ¹_ℂ`. -/
def param : Fin 3 → MvPolynomial (Fin 2) ℂ :=
  fun i ↦
    if i = 0 then MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2
    else if i = 1 then
      MvPolynomial.C (-Complex.I) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
    else 2 * MvPolynomial.X 0 * MvPolynomial.X 1

/-- Each coordinate of `param` is homogeneous of degree two. -/
theorem param_isHomogeneous (i : Fin 3) : (param i).IsHomogeneous 2 := by
  fin_cases i
  · simpa [param] using
      ((MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) 2).sub
        (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) 2))
  · simpa [param] using
      ((MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) 2).add
        (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (1 : Fin 2) 2)).C_mul
          (-Complex.I)
  · have h2 : (MvPolynomial.C (2 : ℂ) : MvPolynomial (Fin 2) ℂ) = 2 := map_ofNat _ 2
    simpa [param, h2, mul_assoc] using
      ((MvPolynomial.isHomogeneous_X (R := ℂ) (0 : Fin 2)).mul
        (MvPolynomial.isHomogeneous_X (R := ℂ) (1 : Fin 2))).C_mul (2 : ℂ)

/-- The parametrization lands on the Fermat equation. -/
theorem param_sq_sum : param 0 ^ 2 + param 1 ^ 2 + param 2 ^ 2 = 0 := by
  have hI : (MvPolynomial.C (-Complex.I) : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
    rw [← map_pow, neg_sq, Complex.I_sq, map_neg, map_one]
  change (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2) ^ 2 +
    (MvPolynomial.C (-Complex.I) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)) ^ 2 +
    (2 * MvPolynomial.X 0 * MvPolynomial.X 1) ^ 2 = 0
  rw [mul_pow, hI]
  ring

/-- The polynomial map sending the plane coordinates to `param`. -/
def paramHom : MvPolynomial (Fin 3) ℂ →+* MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.eval₂Hom MvPolynomial.C param

/-- The Fermat equation lies in the kernel of `paramHom`. -/
theorem paramHom_equation : paramHom equation = 0 := by
  simp only [paramHom, equation, map_add, map_pow, MvPolynomial.eval₂Hom_X']
  exact param_sq_sum

/-- The spectrum of the dehomogenized chart coordinate ring. -/
abbrev affineChartSpec : Scheme :=
  Spec (.of (MvPolynomial (ULift.{0} (Fin 1)) ℂ))

/-- Comparison of a standard `ℙ¹` chart with the spectrum of its dehomogenized coordinate ring. -/
def chartToAffineSpec (i : Fin 2) :
    (ProjectiveLine.standardOpens ℂ i).toScheme ⟶ affineChartSpec :=
  (ProjectiveSpace.CoordinateChart.iso 1 i).hom ≫
    (AffineSpace.SpecIso (ULift.{0} (Fin 1)) (CommRingCat.of ℂ)).hom

/-- Linear forms used to project the Fermat conic onto `ℙ¹_ℂ` on a pair of complementary charts. -/
def projectionCoords (second : Bool) : Fin 2 → MvPolynomial (Fin 3) ℂ :=
  fun i ↦
    if second then
      if i = 0 then MvPolynomial.X 2
      else -MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
    else if i = 0 then MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
    else MvPolynomial.X 2

end AlgebraicGeometry.ComplexConic
