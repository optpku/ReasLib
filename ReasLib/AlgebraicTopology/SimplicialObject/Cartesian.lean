/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Cartesian morphisms of simplicial objects

A morphism of simplicial objects is cartesian when every simplex-operator
naturality square is a pullback.
-/

@[expose]
public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

/-- A morphism of simplicial objects is cartesian, equivalently the source is cartesian over
the target, when every simplex-operator naturality square is a fibre square. -/
class IsCartesian {Y X : SimplicialObject C} (a : Y ⟶ X) : Prop where
  /-- Each simplex-operator naturality square is a fibre square. -/
  isPullback {n m : SimplexCategory} (φ : n ⟶ m) :
    IsPullback (a.app (op m)) (Y.map φ.op) (X.map φ.op) (a.app (op n))

end CategoryTheory.SimplicialObject
