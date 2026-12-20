/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import Mathlib.CategoryTheory.InducedCategory

/-!
# The category of algebraic spaces over a scheme

For a base scheme `S`, `AlgebraicSpace.Cat S` takes algebraic spaces over `S`
as objects and natural transformations between their functors of points as
morphisms. These functors are presheaves of types on the category of schemes over
`S`, so identities and composition are inherited from that presheaf category.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry.Scheme

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The category of algebraic spaces over `S`, induced by their functors of points. -/
abbrev Cat (S : Scheme.{u}) :=
  InducedCategory ((Over S)ᵒᵖ ⥤ Type u) (fun X : AlgebraicSpace S => X.functorOfPoints)

end AlgebraicGeometry.AlgebraicSpace
