/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianPullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AbelianExtensionByZero
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ClosedImmersion.Complement
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# The adjunction unit for a closed immersion

For a closed immersion `i : Z ⟶ X` and an abelian sheaf `F` on the small étale
site of `X`, `closedOpenUnit` is the canonical map from `F` to the direct image
of its inverse image on `Z`. This is the closed-immersion map used in
open–closed localization.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale

variable {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- The inverse-image/direct-image unit for a closed immersion on abelian étale sheaves. -/
def closedOpenUnit :
    F ⟶ ((smallEtalePullback i).sheafPushforwardContinuous AddCommGrpCat.{u}
      X.smallEtaleTopology Z.smallEtaleTopology).obj ((abelianInverseImage i).obj F) :=
  (abelianAdjunctionDirectImage i).unit.app F

end AlgebraicGeometry.Scheme.Etale
