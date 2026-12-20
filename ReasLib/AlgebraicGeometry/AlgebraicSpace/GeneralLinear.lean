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
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Group
public import ReasLib.AlgebraicGeometry.GeneralLinear.GroupScheme

/-!
# General linear group algebraic spaces

The general linear group algebraic space over an algebraic space `B` over `S` is the
functor-of-points product of `B` with the base-changed general linear group scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits
open scoped AlgebraicGeometry CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.GeneralLinear

/-- The slice morphism induced by precomposition with a morphism of schemes over `S`. -/
def overMap {S : Scheme.{u}} {T T' : Over S} (g : T' ⟶ T) :
    ofOver T' ⟶ ofOver T := yoneda.map g

/-- The slice morphism induced by precomposition with a morphism of schemes over `S`. -/
def sliceMap {S : Scheme.{u}} {B : AlgebraicSpace S} {T T' : Over S}
    (g : T' ⟶ T) (t : ofOver T ⟶ B) :
    (Over.mk (overMap g ≫ t) : Over B) ⟶
      (Over.mk t : Over B) :=
  Over.homMk (overMap g) rfl

end AlgebraicGeometry.AlgebraicSpace.GeneralLinear
