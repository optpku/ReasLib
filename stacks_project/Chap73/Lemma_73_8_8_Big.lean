/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Over.Topos
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Ph.Site
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Big ph sheaf functors on algebraic spaces

Postcomposition and pullback on slice categories induce the big ph sheaf
functors. The big ph morphism is the canonical morphism for the slice topology.
-/

@[expose] public section

open CategoryTheory
open Opposite
open scoped MorphismOfTopoiIn

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Ph.Big

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

/-- Postcomposition on the big ph slice categories. -/
abbrev map (f : Y ⟶ X) : Over Y ⥤ Over X :=
  CategoryTheory.Over.Site.mapFunctor f

variable (f : Y ⟶ X)

#check (CategoryTheory.Over.Site.mapFunctor f : Over Y ⥤ Over X)

#check (CategoryTheory.Over.Site.pullbackFunctor f : Over X ⥤ Over Y)

end AlgebraicGeometry.AlgebraicSpace.Ph.Big
