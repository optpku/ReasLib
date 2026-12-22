/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.BaseChange
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Etale.SmallEtaleComparison

/-!
# Geometry of the represented big-versus-small étale comparison

The comma arrows, atlas, and its pullbacks give geometric charts independent
of direct-image coefficient universes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Functor CategoryTheory.Limits
open Opposite FiberedCategoryOver.Groupoids
open CategoryTheory.CategoryOfElements CategoryTheory.Sheaf.InternalModule
open Limits.Types
open scoped Bicategory

noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace
variable {S : Scheme.{u}}

/-- The scheme `U₀ = atlas_F ×_G V` covering `V ×_G F`. -/
def coverScheme {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) : Over S :=
  ReasLibPullback.pullbackOverAtlas (homFunctor f) V.hom G.representableDiagonal
    (AtlasInput.map F) (𝟙 _)

/-- The structure morphism `U₀ ⟶ F`. -/
def coverHom {F G : AlgebraicSpace S} (f : F ⟶ G) (V : smallEtaleSite G) :
    ofOver (coverScheme f V) ⟶ F :=
  ReasLibPullback.pullbackOverAtlasFst (homFunctor f) V.hom G.representableDiagonal
      (AtlasInput.map F) (𝟙 _) ≫
    AtlasInput.map F

end AlgebraicGeometry.AlgebraicSpace
