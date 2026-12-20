/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism

/-!
# Products of algebraic spaces

The binary product of algebraic spaces over a scheme `S` is the algebraic space whose functor of
points is the functor-category product of the functors of points. This is a product in the
category of algebraic spaces over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- Functor-of-points binary products exist in the presheaf category on schemes over `S`. -/
instance instHasBinaryProductsFunctorOfPoints {S : Scheme.{u}} :
    HasBinaryProducts ((Over S)ᵒᵖ ⥤ Type u) :=
  inferInstance

end AlgebraicGeometry.AlgebraicSpace
