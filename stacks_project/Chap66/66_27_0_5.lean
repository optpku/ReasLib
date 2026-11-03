/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.AffineLocalization
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- 66.27.0.5: if `f : ofOver U ⟶ Y` is étale and `U.left` is affine, the affine étale
site of `ofOver U` is the localization of the affine étale site of `Y` at its chart. -/

