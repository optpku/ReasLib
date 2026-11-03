/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Fppf.Point
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

/- Remark 59.30.2 (1): a compatible limiting neighborhood is initial. -/

/- In the affine specialization, the limiting cone records the stalk presentation
`B = colim C` together with the compatible neighborhood elements `x_C`. -/

/- Remark 59.30.2 (2): an initial neighborhood computes sheaf evaluation. -/

/- Remark 59.30.2 (3): the represented affine fppf point is characterized by locality and
splitting of faithfully flat finitely presented ring maps. -/

