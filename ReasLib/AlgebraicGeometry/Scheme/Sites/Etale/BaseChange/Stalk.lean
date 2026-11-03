/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.DirectImage.BaseChange

/-!
# Strict-henselization criterion for étale base change
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

section Cohomology

variable [∀ Z : Scheme.{u}, HasSheafify Z.smallEtaleTopology AddCommGrpCat.{u}]
    [∀ Z : Scheme.{u}, HasExt.{u} (Sheaf Z.smallEtaleTopology AddCommGrpCat.{u})]
    [∀ {A B : Scheme.{u}} (morphism : A ⟶ B),
      ((smallEtalePullback morphism).sheafPushforwardContinuous AddCommGrpCat.{u}
        B.smallEtaleTopology A.smallEtaleTopology).IsRightAdjoint]

end Cohomology

end AlgebraicGeometry.Scheme.Etale.BaseChange
