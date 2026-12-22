/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Sheafification
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Atlas charts for the small étale site

For an algebraic space `X` over a scheme `S`, the stored atlas witness gives a scheme
over `S` and a map from its representable presheaf to the functor of points of `X`.
The atlas map is representable étale and locally surjective for the étale topology
on schemes over `S`.

The affine schemes étale over the atlas form the category `AffineEtale` of the atlas.
Its small model `AtlasCharts.Index` provides a small category of affine étale charts.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts
variable {S : Scheme.{u}} (X : AlgebraicSpace S)

/-- A small family of affine charts over the supplied scheme atlas. -/
abbrev Index := SmallModel.{u} (AtlasInput.scheme X).left.AffineEtale

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts
