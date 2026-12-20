/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import Mathlib.CategoryTheory.Whiskering

/-!
# Functorial base change of algebraic spaces

Base change acts on morphisms by restriction of natural transformations and
commutes with composition of base morphisms up to a canonical isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An isomorphism of functors of points induces an isomorphism of algebraic
spaces over the same base. -/
def isoOfFunctorOfPoints {S : Scheme.{u}} {X Y : AlgebraicSpace S}
    (e : X.functorOfPoints ≅ Y.functorOfPoints) : X ≅ Y where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

end AlgebraicGeometry.AlgebraicSpace
