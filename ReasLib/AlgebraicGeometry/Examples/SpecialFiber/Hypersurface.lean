/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Basic.Complex.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.IdealClosure
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Split-conic and double-line families over the complex affine line

Explicit `Proj` hypersurfaces in `ProjectiveSpace.scheme (Polynomial ℂ) 2` over
`Spec (Polynomial ℂ)`, used as degeneration examples with special fibre at the
origin.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.SplitConicOverLine

/-- The affine line `A^1_C = Spec (Polynomial ℂ)`. -/
abbrev base : Scheme :=
  Spec (CommRingCat.of (Polynomial ℂ))

/-- The closed-point morphism `Spec ℂ ⟶ Spec (Polynomial ℂ)` induced by evaluation at `0`. -/
def originHom : Spec (CommRingCat.of ℂ) ⟶ base :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ℂ)))

/-- The origin `0` of `Spec (Polynomial ℂ)`, as the image of the closed point of `Spec ℂ`. -/
def origin : base :=
  originHom (IsLocalRing.closedPoint ℂ)

/-- The homogeneous equation `T₁ * T₂ - T * T₀ ^ 2` in `ℙ²` over `Polynomial ℂ`. -/
def equation : MvPolynomial (Fin 3) (Polynomial ℂ) :=
  MvPolynomial.X 1 * MvPolynomial.X 2 -
    MvPolynomial.C Polynomial.X * MvPolynomial.X 0 ^ 2

end AlgebraicGeometry.SplitConicOverLine

namespace AlgebraicGeometry.DoubleLineOverLine

/-- The affine line `A^1_C`, identified with `SplitConicOverLine.base`. -/
abbrev base : Scheme :=
  SplitConicOverLine.base

/-- The origin of `Spec (Polynomial ℂ)`. -/
abbrev origin : base :=
  SplitConicOverLine.origin

/-- The homogeneous equation `T₀ ^ 2 - T * T₁ * T₂` of a double line in `ℙ²`. -/
def equation : MvPolynomial (Fin 3) (Polynomial ℂ) :=
  MvPolynomial.X 0 ^ 2 -
    MvPolynomial.C Polynomial.X * MvPolynomial.X 1 * MvPolynomial.X 2

end AlgebraicGeometry.DoubleLineOverLine
