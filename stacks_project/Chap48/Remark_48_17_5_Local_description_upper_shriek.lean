/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.LocalDescription
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Remark 48.17.5 (Local description upper shriek): on compatible affine opens
`U ⊆ X` and `V ⊆ Y`, affine derived global sections identify the restriction of
`upperShriek f C M.plus` to `U` with the presentation-defined ring upper-shriek functor applied to the
affine model of the restriction of `E` to `V`. -/

