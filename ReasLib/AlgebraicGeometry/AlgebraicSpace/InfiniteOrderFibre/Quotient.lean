/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Sheafification.Lift

/-!
# Semilinear integer-translation quotient spaces

The small étale quotient sheaves of the spectrum and affine-line actions give algebraic
spaces over the integral base, with their canonical quotient projections and induced map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre

/-- The algebraic space represented by the field spectrum over the integral base. -/
def Z (K : Type u) [Field K] [CharZero K] : AlgebraicSpace Scheme.specULiftZ.{u} :=
  ofOver (specOver K)

/-- The functor of points of the represented field spectrum is its Yoneda presheaf. -/
theorem Z_functorOfPoints (K : Type u) [Field K] [CharZero K] :
    (Z K).functorOfPoints = yoneda.obj (specOver K) := rfl

/-- The algebraic space represented by the affine line over the integral base. -/
def W (K : Type u) [Field K] [CharZero K] : AlgebraicSpace Scheme.specULiftZ.{u} :=
  ofOver (affineOver K)

/-- The functor of points of the represented affine line is its Yoneda presheaf. -/
theorem W_functorOfPoints (K : Type u) [Field K] [CharZero K] :
    (W K).functorOfPoints = yoneda.obj (affineOver K) := rfl

/-- The affine-line projection as a morphism of represented algebraic spaces. -/
def q (K : Type u) [Field K] [CharZero K] : W K ⟶ Z K :=
  ofOverMap (structureHom K)

end AlgebraicGeometry.AlgebraicSpace.InfiniteOrderFibre
