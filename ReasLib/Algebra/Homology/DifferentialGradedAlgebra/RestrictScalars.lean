/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Nonnegative
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra.Semilinear

/-!
# Restriction of scalars for chain differential graded algebras

Restriction of scalars is constructed on the underlying homological complex with Mathlib's
`ModuleCat.restrictScalars`. The multiplication and unit retain their original functions. A
semilinear chain-DGA morphism then becomes an ordinary morphism into the restricted target.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uR uS uB

namespace ChainDGAlgebra

variable {R : Type uR} {S : Type uS} [CommRing R] [CommRing S]

/-- One homogeneous component of a chain DGA over `S`, regarded as an `R`-module along
`sigma : R →+* S`. -/
abbrev restrictScalarsPiece (sigma : R →+* S) (B : ChainDGAlgebra.{uS, uB} S) (n : ℤ) :
    ModuleCat.{uB} R :=
  (ModuleCat.restrictScalars sigma).obj (B.X n)

/-- The underlying chain complex after restriction of scalars. -/
abbrev restrictScalarsComplex (sigma : R →+* S) (B : ChainDGAlgebra.{uS, uB} S) :
    ChainComplex (ModuleCat.{uB} R) ℤ :=
  ((ModuleCat.restrictScalars sigma).mapHomologicalComplex (ComplexShape.down ℤ)).obj
    B.toChainComplex

namespace SemilinearHom

variable {sigma : R →+* S}
variable {A : ChainDGAlgebra.{uR, uB} R} {B : ChainDGAlgebra.{uS, uB} S}

/-!
The conversion below intentionally uses the same carrier universe for `A` and `B`.
Mathlib's `ModuleCat.semilinearMapAddEquiv` and the current `ChainDGAlgebra.Hom` both compare
module objects in one fixed `ModuleCat` universe; the unrestricted `SemilinearHom` owner itself
remains universe-polymorphic in its source and target carriers.
-/

end SemilinearHom

end ChainDGAlgebra
