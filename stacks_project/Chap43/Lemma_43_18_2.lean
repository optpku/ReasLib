/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.ExteriorProduct.Intersection
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

variable {k : Type u} [Field k] [IsAlgClosed k]
  (X Y : SchemeOverField k) [Variety X] [Variety Y]
  [Scheme.Regular X.left] [Scheme.Regular Y.left]
  (r s : ℤ)

/- Lemma 43.18.2 (1): pulling `beta` back along the projection to `Y` gives
the exterior product `[X] × beta`. -/

/- Lemma 43.18.2 (2): pulling `alpha` back along the projection to `X` gives
the exterior product `alpha × [Y]`. -/

/- Lemma 43.18.2 (3): the exterior factors `alpha × [Y]` and `[X] × beta`
intersect properly on `X ⨯ Y`. -/

/- Lemma 43.18.2 (4): the pullbacks along the projections to `X` and `Y`
intersect properly on `X ⨯ Y`. -/

/- Lemma 43.18.2 (5): `alpha × beta` is the intersection of
`alpha × [Y]` with `[X] × beta` in degree `r + s`. -/

/- Lemma 43.18.2 (6): the exterior-factor intersection equals the type-correct
intersection of the pullbacks `pr_X⁺(alpha)` and `pr_Y⁺(beta)`. -/

end AlgebraicGeometry.CycleGroup
