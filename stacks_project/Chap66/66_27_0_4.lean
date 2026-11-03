/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Localization
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- 66.27.0.4: if `f : X ⟶ Y` is étale between algebraic spaces and `X` is a scheme, then
`X` is an object of `Y_étale` and the small étale ringed sites are identified
`(X_étale, 𝒪_X) = (Y_étale / X, 𝒪_Y |_{Y_étale / X})`. -/

