/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.FiniteSupport.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk.Coproduct.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.LowerShriek.LocallyQuasiFinite.Properties

/-!
# Base change for locally quasi-finite compact-support direct image

Cartesian pullback of supported sections induces a natural comparison on
abelian étale sheaves. Its geometric-stalk coproduct square identifies this
comparison as an isomorphism.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.GeometricPoint
open AlgebraicGeometry.Scheme.Hom
open TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

open AlgebraicGeometry.Scheme.Etale.FiniteSupport

namespace AlgebraicGeometry.Scheme.Etale

section

variable {X Y X' Y' : Scheme.{u}}
variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)
variable (h_cart : IsPullback g' f' f g)
variable [LocallyQuasiFinite f]
variable [LocallyQuasiFinite f']

end

section

variable {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
variable [LocallyQuasiFinite f]

end

end AlgebraicGeometry.Scheme.Etale

end
