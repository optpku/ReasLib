/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.InheritedPrecoverage.Basic
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.Topos.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Basic.Core
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.Restriction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Topology

/-!
# Inverse-image identification of small-étale restrictions

A 1-morphism `f : Y ⟶ X` of categories fibred in groupoids identifies the
small-étale restriction of `f⁻¹ F` at `y` with the small-étale restriction of
`F` at `f(y)`, after reindexing along `p(f(y)) = p(y)`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open FiberedCategoryOver.Groupoids
open AlgebraicGeometry.Scheme
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {Y X : GroupoidsOver S} (f : Y ⟶ X)

/-- Scheme identification `p(f(y)) = p(y)` induced by commutativity of `f`. -/
theorem map_obj_left_eq (y : Y.total) :
    (X.p.obj ((toFunctor f).obj y)).left = (Y.p.obj y).left :=
  congrArg Over.left (Functor.congr_obj (comm f) y)

/-- The functor on small étale sites induced by `p(f(y)) = p(y)`. -/
def transportEtaleFunctor (y : Y.total) :
    (Y.p.obj y).left.Etale ⥤ (X.p.obj ((toFunctor f).obj y)).left.Etale :=
  (eqToIso (congrArg (fun U : Scheme.{u} => Cat.of U.Etale)
      (map_obj_left_eq f y).symm)).hom.toFunctor

/-- Transport of an étale neighborhood of `p(y)` to an étale neighborhood of
`p(f(y))` along `map_obj_left_eq`. -/
def transportEtale (y : Y.total) (V' : (Y.p.obj y).left.Etale) :
    (X.p.obj ((toFunctor f).obj y)).left.Etale :=
  (transportEtaleFunctor f y).obj V'

/-- Transport of morphisms of étale neighborhoods along `map_obj_left_eq`. -/
def transportEtale_map (y : Y.total) {V' W' : (Y.p.obj y).left.Etale} (i : V' ⟶ W') :
    transportEtale f y V' ⟶ transportEtale f y W' :=
  (transportEtaleFunctor f y).map i

/-- The object map of `transportEtaleFunctor` is `transportEtale`. -/
theorem transportEtaleFunctor_obj (y : Y.total) (V' : (Y.p.obj y).left.Etale) :
    (transportEtaleFunctor f y).obj V' = transportEtale f y V' :=
  rfl

variable [HasSheafify Y.etaleTopology (Type (u + 1))]
variable [HasWeakSheafify Y.etaleTopology (Type (u + 1))]
variable [HasWeakSheafify X.etaleTopology (Type (u + 1))]

end AlgebraicGeometry.GroupoidsOver
