/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.LaurentSeries
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.SumSquaresConic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.SplitConic
public import ReasLib.AlgebraicGeometry.Scheme.Topology.RegularLocus
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
import Mathlib.Tactic.Ring
import ReasLib.AlgebraicGeometry.ProjectiveSpace.VectorSpace
import ReasLib.AlgebraicGeometry.Scheme.Variety.Properties
import ReasLib.AlgebraicGeometry.Scheme.Geometrically.PointwiseRegular
import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal
import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Regular
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Basic
import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Noetherian
import ReasLib.CategoryTheory.Monoidal.Picard
import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOpenSections
import ReasLib.Algebra.DirectSum.InternalGrading
import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Reindex
import Mathlib.CategoryTheory.GradedObject.Braiding
import ReasLib.CategoryTheory.GradedObject.Monoid
import Mathlib.CategoryTheory.RepresentedBy
import Mathlib.AlgebraicGeometry.Sites.Representability
import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Closure
import ReasLib.AlgebraicGeometry.Scheme.Morphism.SchemeTheoreticImage.Reduced

/-!
# Splitting a sum of squares over complex power series

In the homogeneous coordinate ring over `PowerSeries ℂ`, the polynomial
`T₁² + T₂²` factors as `(T₁ + i T₂)(T₁ - i T₂)`, with `i` viewed as a
constant power series. This factorization gives the two linear equations for
the components of the projective zero locus of the sum of squares over that base.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

namespace AlgebraicGeometry.SumSquaresConic

/-- Over complex power series, the sum of two squares factors into two linear terms. -/
theorem complexFactorization :
    (MvPolynomial.X 1 : MvPolynomial (Fin 3) (PowerSeries ℂ)) ^ 2 +
        MvPolynomial.X 2 ^ 2 =
      (MvPolynomial.X 1 + MvPolynomial.C (PowerSeries.C Complex.I) * MvPolynomial.X 2) *
        (MvPolynomial.X 1 - MvPolynomial.C (PowerSeries.C Complex.I) * MvPolynomial.X 2) := by
  have hI : (MvPolynomial.C (PowerSeries.C Complex.I) :
      MvPolynomial (Fin 3) (PowerSeries ℂ)) ^ 2 = -1 := by
    rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]
  rw [← sq_sub_sq, mul_pow, hI]
  ring

end AlgebraicGeometry.SumSquaresConic
