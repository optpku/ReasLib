/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.HomSmall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint.EtaleNeighborhood
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-!
# Local smallness of the étale site of an algebraic space

For an algebraic space `X` over a scheme `S`, the category of algebraic spaces étale
over `X` is locally small in the universe of `S`. The forgetful functor to the slice
category of algebraic spaces over `X` is faithful, so its hom-types inherit smallness
from the slice category.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.SpacesEtale.AtlasCharts
variable {S : Scheme.{u}} (X : AlgebraicSpace S)

instance spacesLocallySmall : LocallySmall.{u} (spacesEtaleSite X) := by
  refine ⟨fun U V => small_of_injective.{u}
    (f := fun f : U ⟶ V => (f.left : U.left ⟶ V.left)) ?_⟩
  intro f g h
  exact MorphismProperty.Over.Hom.ext (A := U) (B := V) h

end AlgebraicGeometry.AlgebraicSpace.SpacesEtale.AtlasCharts
