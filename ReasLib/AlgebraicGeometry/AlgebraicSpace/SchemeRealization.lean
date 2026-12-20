/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CartesianMonoidal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Realization of schemes as algebraic spaces

Schemes over `S` embed into algebraic spaces over `S`, with structural morphisms,
fibre-product projections, and product comparisons.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry CategoryTheory MonoidalCategory
open CartesianMonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.SchemeRealization

/-- The morphism of algebraic spaces represented by a morphism of schemes over `S`. -/
def ofOverMap {S : Scheme.{u}} {U V : Over S} (f : U ⟶ V) : ofOver U ⟶ ofOver V :=
  (yoneda.map f : yoneda.obj U ⟶ yoneda.obj V)

/-- The morphism `T ⟶ U` associated to a `T`-point of `ofOver U`. -/
def ofOverPoint {S : Scheme.{u}} {U : Over S} {T : (Over S)ᵒᵖ}
    (p : (ofOver U).functorOfPoints.obj T) : T.unop ⟶ U :=
  (yonedaEquiv.symm p).app (op T.unop) (𝟙 _)

/-- The identity `T`-point of `ofOver T`. -/
def ofOverIdPoint {S : Scheme.{u}} (T : Over S) :
    (ofOver T).functorOfPoints.obj (op T) :=
  yonedaEquiv (𝟙 (yoneda.obj T))

end AlgebraicGeometry.AlgebraicSpace.SchemeRealization
