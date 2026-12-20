/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Pullback

/-!
# Inverse image of sheafified representables on small étale sites

For a scheme morphism and an étale object over its target, the inverse image
of the sheafified representable is canonically isomorphic to the sheafified
representable of the base-changed object. The isomorphism specializes the
general comparison for sheafified representables to small étale base change,
assuming weak sheafification and the required left Kan extensions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Functor.SheafifiedRepresentable

universe u w

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable [HasWeakSheafify X.smallEtaleTopology (Type (max w (u + 1)))]
variable [HasWeakSheafify Y.smallEtaleTopology (Type (max w (u + 1)))]
variable [∀ P : Y.Etaleᵒᵖ ⥤ Type (max w (u + 1)),
  (smallEtalePullback f).op.HasLeftKanExtension P]

/-- Inverse image of a sheafified representable on the small étale site is the
sheafified representable of its base change. -/
noncomputable def smallEtaleInverseImage_representableIso (V : Y.Etale) :
    ((smallEtalePullback f).sheafPullback (Type (max w (u + 1)))
      Y.smallEtaleTopology X.smallEtaleTopology).obj
        (Y.smallEtaleTopology.uliftSheafifiedRepresentable.{max w (u + 1), u, u + 1} V) ≅
      X.smallEtaleTopology.uliftSheafifiedRepresentable.{max w (u + 1), u, u + 1}
        ((smallEtalePullback f).obj V) :=
  (pullbackIso (smallEtalePullback f) Y.smallEtaleTopology X.smallEtaleTopology V).symm

end AlgebraicGeometry.Scheme
