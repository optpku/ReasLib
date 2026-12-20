/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Algebraic spaces locally of finite type and isomorphic over an open

These spaces form a full subcategory of algebraic spaces over the base scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- An algebraic space is isomorphic to its base over an open when its restricted functor of
points has an invertible morphism to the terminal presheaf. -/
def IsIsoOverSchemeOpen {S : Scheme.{u}} (X : AlgebraicSpace S) (U : S.Opens) : Prop :=
  IsIso (Functor.whiskerLeft (Over.map U.ι).op (Limits.terminal.from X.functorOfPoints))

namespace LocallyOfFiniteTypeOverOpen

end LocallyOfFiniteTypeOverOpen

end AlgebraicGeometry.AlgebraicSpace
