/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.LocalComparison
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.Product.Tangent
public import ReasLib.AlgebraicGeometry.FormalDeformation.Smooth
public import ReasLib.AlgebraicGeometry.FormalDeformation.Differential
public import ReasLib.RingTheory.Extension.Cotangent.FiniteDimensional

/-!
# Deformation comparisons at isolated singularities

For a finite-type algebra smooth away from finitely many distinct closed points,
localization, henselization, and completion give smooth deformation comparisons
and bijections of tangent spaces.
-/

@[expose] public section

open CategoryTheory Algebra PrimeSpectrum RingPairCat RingHom.SquareZeroExtension
open scoped BasedFunctor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {P : Type u} [CommRing P] [Algebra k P]
variable {ι : Type u} [Finite ι]

namespace FlatAlgebraCat

variable [henselianPairInclusion.IsRightAdjoint]

end FlatAlgebraCat
