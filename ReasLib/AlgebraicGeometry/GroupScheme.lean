/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Group schemes

A group scheme over `S` is an internal group in the category of schemes over `S`.
Its multiplication is defined on the fiber product over `S`, and its unit is a
section of the structure morphism. Pullback along a morphism `T ⟶ S` transports the
group structure to a group scheme over `T`.
-/

universe u

namespace AlgebraicGeometry

/-- A group scheme over a scheme `S` is an internal group object in the category of
schemes over `S`. -/
public abbrev GroupScheme (S : Scheme.{u}) : Type (u + 1) :=
  CategoryTheory.Grp (CategoryTheory.Over S)

namespace GroupScheme

/-- The base change of a group scheme along a morphism of base schemes. -/
public noncomputable def baseChange {S T : Scheme.{u}} (G : GroupScheme S) (f : T ⟶ S) :
    GroupScheme T :=
  (CategoryTheory.Over.pullback f).mapGrp.obj G

end GroupScheme

end AlgebraicGeometry
