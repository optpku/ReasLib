/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.StrictHenselianSections

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

@[expose] public section

set_option backward.privateInPublic true

noncomputable section

namespace AlgebraicGeometry.Scheme

variable [∀ X : Scheme.{u}, HasWeakSheafify X.smallEtaleTopology (Type (u + 1))]

/-- Construct the Kan extensions used by inverse image explicitly. -/
private abbrev geometricPullbackExtensionExists {X Y : Scheme.{u}} (f : X ⟶ Y)
    (P : Y.Etaleᵒᵖ ⥤ Type (u + 1)) :
    (smallEtalePullback f).op.HasLeftKanExtension P :=
  (@Functor.pointwiseLeftKanExtensionIsUniversal _ _ _ _ _ _
    (smallEtalePullback f).op P (fun U ↦ @HasColimitsOfShape.has_colimit _ _ _ _
      (HasColimitsOfSize.has_colimits_of_shape (C := Type (u + 1))
        (CostructuredArrow (smallEtalePullback f).op U)) _)).hasInitial

end AlgebraicGeometry.Scheme

end
