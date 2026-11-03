/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.IdealClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.AlgebraicGeometry.Scheme.SpecialFiber
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ExceptionalCurve.Contraction

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.SplitConic

variable (R : Type u) [CommRing R] (π : R)

/-- The homogeneous equation of the split conic degeneration. -/
def equation : MvPolynomial (Fin 3) R :=
  MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.C π * MvPolynomial.X 0 ^ 2

/-- Choose the coordinate pair `(T0,T1)` or `(T0,T2)`. -/
def projectionCoordinates (second : Bool) : Fin 2 → Fin 3 :=
  fun i ↦ if i = 0 then 0 else if second then 2 else 1

/-- The complementary coordinate pair is `(T₂, πT₀)` or `(T₁, πT₀)`, according to which
projection is being extended. -/
def complementaryProjectionCoordinates (second : Bool) :
    Fin 2 → MvPolynomial (Fin 3) R :=
  fun i ↦ if i = 0 then MvPolynomial.X (if second then 1 else 2)
    else MvPolynomial.C π * MvPolynomial.X 0

/-- The closed point `[1 : 0]` in the target projective line. -/
def projectionCenterPoint [IsLocalRing R] : ProjectiveSpace.scheme R 1 :=
  (ProjectiveLine.zeroSection R).base (IsLocalRing.closedPoint R)

section Domain

variable [IsDomain R]

end Domain

section DiscreteValuationRing

variable [IsDomain R] [IsDiscreteValuationRing R] [Fact (Irreducible π)]

end DiscreteValuationRing

section Degeneration

variable [IsDomain R] [IsDiscreteValuationRing R] [Fact (Irreducible π)]

end Degeneration

end AlgebraicGeometry.SplitConic
