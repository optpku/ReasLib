/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.SpacesHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.ToSpec
public import ReasLib.CategoryTheory.Sites.Topos.InternalModule

/-! # Comparison of étale module pushforward with scheme pushforward -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open Opposite TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {Y : Scheme.{u}} {X : AlgebraicSpace Y}

/-- The structure morphism of a scheme over `Y`, as a morphism of algebraic spaces. -/
def overHomToBase (T : Over Y) : ofOver T ⟶ ofOver (Over.mk (𝟙 Y)) :=
  ofOverMap (Over.homMk T.hom (Category.comp_id T.hom))

/-- `overHomToBase T` is `ofOverMap` of `T.hom`. -/
theorem overHomToBase_eq (T : Over Y) :
    overHomToBase T = ofOverMap (Over.homMk T.hom (Category.comp_id T.hom)) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Modules
