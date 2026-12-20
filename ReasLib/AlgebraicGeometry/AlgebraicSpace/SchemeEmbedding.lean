/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# The scheme embedding into algebraic spaces

Schemes over a fixed base are represented by algebraic spaces, and morphisms are sent to their
Yoneda transformations.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The functor sending a scheme over `S` to its represented algebraic space over `S`. -/
def schemeFunctor (S : Scheme.{u}) : Over S ⥤ AlgebraicSpace S where
  obj := ofOver
  map f := (yoneda.map f : yoneda.obj _ ⟶ yoneda.obj _)
  map_id object := yoneda.map_id object
  map_comp first second := yoneda.map_comp first second

end AlgebraicGeometry.AlgebraicSpace
