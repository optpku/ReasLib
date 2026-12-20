/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Coordinate divisors on the relative projective line

The two standard homogeneous coordinates determine closed subschemes of the projective line
over an arbitrary scheme by pullback from the integral model.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveLine.Relative

/-- The projection from the relative projective line to its integral projective-line model. -/
abbrev toIntegerModel (S : Scheme.{u}) :
    ProjectiveSpace 1 S ⟶ ProjectiveLine.scheme (ULift.{u} ℤ) :=
  pullback.snd (terminal.from S)
    (terminal.from (ProjectiveLine.scheme (ULift.{u} ℤ)))

/-- The homogeneous zero locus `V(T₁)` in the integral projective line. -/
def zeroCoordinateLocus :
    TopologicalSpace.Closeds (ProjectiveLine.scheme (ULift.{u} ℤ)) :=
  ⟨ProjectiveSpectrum.zeroLocus (ProjectiveLine.grading (ULift.{u} ℤ))
      {ProjectiveLine.y (ULift.{u} ℤ)},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

/-- The homogeneous zero locus `V(T₀)` in the integral projective line. -/
def infinityCoordinateLocus :
    TopologicalSpace.Closeds (ProjectiveLine.scheme (ULift.{u} ℤ)) :=
  ⟨ProjectiveSpectrum.zeroLocus (ProjectiveLine.grading (ULift.{u} ℤ))
      {ProjectiveLine.x (ULift.{u} ℤ)},
    ProjectiveSpectrum.isClosed_zeroLocus _ _⟩

/-- The divisor `D₀ = V(T₁)` on the relative projective line over `S`, with its scheme
structure obtained by pulling back the integral vanishing ideal. -/
noncomputable def zeroDivisor (S : Scheme.{u}) :
    (ProjectiveSpace 1 S).IdealSheafData :=
  (Scheme.IdealSheafData.vanishingIdeal zeroCoordinateLocus).comap (toIntegerModel S)

/-- The divisor `D∞ = V(T₀)` on the relative projective line over `S`, with its scheme
structure obtained by pulling back the integral vanishing ideal. -/
noncomputable def infinityDivisor (S : Scheme.{u}) :
    (ProjectiveSpace 1 S).IdealSheafData :=
  (Scheme.IdealSheafData.vanishingIdeal infinityCoordinateLocus).comap (toIntegerModel S)

end AlgebraicGeometry.ProjectiveLine.Relative
