/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.Stalk
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Coproduct

/-!
# Stalk comparison for étale lower shriek versus fibrewise coproducts

If `f : X ⟶ Y` is separated and locally quasi-finite, the stalk of `f_! F` at a
geometric point `ȳ` compares with the coproduct of the stalks of `F` at
same-field geometric points of `X` over `ȳ`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits Opposite
open CategoryTheory.GrothendieckTopology.Point
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsSeparated f] [LocallyQuasiFinite f]
  [LocallyOfFiniteType f]
variable (ybar : GeometricPoint Y)

section StalkIso

end StalkIso

end AlgebraicGeometry.Scheme.Etale

end
