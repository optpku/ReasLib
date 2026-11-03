/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation

universe u

/- Example 68.13.11: The projection from the affine profinite scheme to its
translation quotient does not factor through a field-valued point. -/

#check (AlgebraicGeometry.isAffine_Spec :
  ∀ (R : CommRingCat.{u}), AlgebraicGeometry.IsAffine (Spec R))

#check (AlgebraicGeometry.AlgebraicSpace.ProfiniteTranslation.instIsReduced_Y :
  ∀ (k : Type u) [Field k] (G : ProfiniteGrp.{u}),
    AlgebraicGeometry.IsReduced (YOver k G).left)

