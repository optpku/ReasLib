/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
public import ReasLib.AlgebraicTopology.SimplicialObject.Cartesian

/-!
# Cartesian simplicial objects over a fixed base

The full subcategory of `Over X` spanned by cartesian structure morphisms.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

/-- The category of simplicial objects equipped with a cartesian morphism to `X`. -/
abbrev CartesianOver (X : SimplicialObject C) :=
  ObjectProperty.FullSubcategory fun (Y : Over X) ↦ IsCartesian Y.hom

namespace CartesianOver

variable {X : SimplicialObject C}

/-- Construct an object cartesian over `X` from a cartesian structure morphism. -/
def ofHom {Y : SimplicialObject C} (a : Y ⟶ X) (ha : IsCartesian a) : CartesianOver X :=
  ⟨Over.mk a, ha⟩

end CartesianOver

end CategoryTheory.SimplicialObject
