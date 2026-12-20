/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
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

/-- A scheme atlas obtained from the supplied algebraic-space object's atlas witness. -/
def atlasOver : Over S := X.atlas.choose

/-- The atlas map carried by the algebraic-space object. -/
def atlasMap : yoneda.obj (atlasOver X) ⟶ X.functorOfPoints := X.atlas.choose_spec.choose

/-- The stored atlas has the required representable étale property. -/
theorem atlasMap_etale :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (atlasMap X) :=
  X.atlas.choose_spec.choose_spec.1

/-- The stored atlas is locally surjective. -/
theorem atlasMap_surjective :
    Presheaf.IsLocallySurjective (Scheme.etaleTopology.over S) (atlasMap X) :=
  X.atlas.choose_spec.choose_spec.2

/-- A small family of affine charts over the supplied scheme atlas. -/
abbrev Index := SmallModel.{u} (atlasOver X).left.AffineEtale

end AlgebraicGeometry.AlgebraicSpace.SmallEtale.AtlasCharts
