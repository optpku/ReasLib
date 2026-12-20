/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback

/-!
# Inverse image on small étale sites

`CategoryTheory.Sheaf.smallEtaleInverseImage` sends sheaves on the target of a scheme
morphism to sheaves on its source. It uses base change of étale objects to define
the sheaf pullback, given the required left Kan extensions and sheafification.
The module also re-exports the definition of constructible étale sheaves.
-/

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
