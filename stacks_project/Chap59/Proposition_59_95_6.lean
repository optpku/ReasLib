/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CohomologicalDimension.AffineFiniteType
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry

noncomputable section

universe u

/- Proposition 59.95.6: if `K` is a field and `X` is an affine scheme of finite
type over `K`, then
`cohomologicalDimension X.left ≤ (topologicalKrullDim X.left).unbotD 0 +
  cohomologicalDimension (Spec (CommRingCat.of K))`. -/

end
