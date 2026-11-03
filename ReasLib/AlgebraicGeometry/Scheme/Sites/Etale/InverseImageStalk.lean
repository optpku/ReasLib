/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Stalk
public import ReasLib.CategoryTheory.Sites.Point.MorphismOfSites
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Point.Category

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.GrothendieckTopology.Point

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

variable [HasWeakSheafify X.smallEtaleTopology (Type u)]
variable [∀ P : Y.Etaleᵒᵖ ⥤ Type u,
  (smallEtalePullback f).op.HasLeftKanExtension P]
variable (xbar : GeometricPoint X)

/-- The geometric point `ȳ = f ∘ x̄` of `Y`. -/
noncomputable def smallEtaleInverseImage_imagePoint :
    GeometricPoint Y :=
  @GeometricPoint.of Y xbar.K inferInstance xbar.isAlgClosed (xbar.hom ≫ f)

end AlgebraicGeometry.Scheme
