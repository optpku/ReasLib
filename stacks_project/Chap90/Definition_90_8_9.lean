/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Versal
import StacksCheckRecall

@[expose] public section

universe u

/- Definition 90.8.9: let F be a category cofibered in groupoids. Let ξ be a
formal object of F lying over R in Ob(Ĉ_Λ). We say ξ is versal if the
corresponding morphism underline ξ : underline R |_{C_Λ} ⟶ F of Remark 90.7.12
is smooth. This is owned by FormalObject.IsVersal. -/

