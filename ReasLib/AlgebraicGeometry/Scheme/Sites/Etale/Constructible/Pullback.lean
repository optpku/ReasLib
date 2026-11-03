/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

@[expose] public section

open CategoryTheory
open AlgebraicGeometry

universe u v w

namespace CategoryTheory.Sheaf

variable {X Y : Scheme.{u}}

/-- The inverse-image functor on sheaves over the small étale sites induced by a scheme morphism. -/
noncomputable abbrev smallEtaleInverseImage
    (f : X ⟶ Y) (D : Type w) [Category.{v} D]
    [HasWeakSheafify X.smallEtaleTopology D]
    [∀ (P : Y.Etaleᵒᵖ ⥤ D), (Scheme.smallEtalePullback f).op.HasLeftKanExtension P] :
    Sheaf Y.smallEtaleTopology D ⥤ Sheaf X.smallEtaleTopology D :=
  (Scheme.smallEtalePullback f).sheafPullback D Y.smallEtaleTopology X.smallEtaleTopology

end CategoryTheory.Sheaf
