/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Subfunctor.Basic

/-!
# Fibers of transformations of presheaves on schemes over a base
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Over

/-- The structure morphism of a scheme over `T`, viewed as a morphism in `Over S`. -/
def fromOver {S : Scheme.{u}} {T : Over S} (T' : Over T.left) :
    (Over.map T.hom).obj T' ⟶ T :=
  Over.homMk T'.hom

/-- Restriction of a section `y : G.obj (op T)` along a scheme `T'` over `T`. -/
def restrictSection {S : Scheme.{u}} {G : (Over S)ᵒᵖ ⥤ Type v}
    {T : Over S} (y : G.obj (op T)) (T' : Over T.left) :
    G.obj (op ((Over.map T.hom).obj T')) :=
  G.map (op (fromOver T')) y

end AlgebraicGeometry.Scheme.Over
