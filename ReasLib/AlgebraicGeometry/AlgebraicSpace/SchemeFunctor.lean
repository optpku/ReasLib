/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points

/-!
# Viewing schemes over a base as algebraic spaces

For a base scheme `S`, `ofOverFunctor S` sends a scheme over `S` to the
algebraic space represented by its functor of points. On morphisms it uses the
natural transformation given by the Yoneda embedding. In the other direction,
`ofOverPreimage` uses full faithfulness of Yoneda to recover the unique
morphism of schemes over `S` inducing a given morphism between these
representable algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The functor sending a scheme over `S` to the associated algebraic space over `S`. -/
def ofOverFunctor (S : Scheme.{u}) : Over S ⥤ AlgebraicSpace S where
  obj := ofOver
  map f := (yoneda.map f : yoneda.obj _ ⟶ yoneda.obj _)
  map_id := yoneda.map_id
  map_comp := yoneda.map_comp

variable {S : Scheme.{u}}

/-- The morphism in `Over S` recovered from a morphism of algebraic spaces between schemes
over `S`. -/
def ofOverPreimage {U V : Over S} (φ : ofOver U ⟶ ofOver V) : U ⟶ V :=
  Yoneda.fullyFaithful.preimage (φ : yoneda.obj U ⟶ yoneda.obj V)

end AlgebraicGeometry.AlgebraicSpace
