/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.HomSmall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.PresentationInclusion
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.CategoryTheory.Limits.EssentiallySmall

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.SpacesEtale.AtlasCharts
variable {S : Scheme.{u}} (X : AlgebraicSpace S)

instance spacesLocallySmall : LocallySmall.{u} (spacesEtaleSite X) := by
  exact locallySmall_of_faithful
    (MorphismProperty.Over.forget (@AlgebraicSpace.Etale S) ⊤ X)

end AlgebraicGeometry.AlgebraicSpace.SpacesEtale.AtlasCharts
