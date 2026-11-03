/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RelativeCycle.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/- Lemma 62.6.11: if `S` is locally Noetherian and `f : X ⟶ S` is smooth of
relative dimension `r ≥ 0`, then for every relative `r`-cycle `α` the support of
`α` is clopen in `X`. A sharper fact used in the proof is that the
fibre-component coefficient function `x ↦ n_x` is locally constant. -/

/- The coefficient of a fibrewise `r`-cycle at those generic points of the fibre
`X_s` which specialize to `x`, where `s` is the image of `x`. Under smoothness of
relative dimension `r` this is the coefficient `n_x` of the unique irreducible
component of `X_s` through `x`. -/

/- The fibre-component coefficient is the finite sum of coefficients of generic
points of the fibre specializing to the given point. -/

/- If `α` is a relative `r`-cycle on a smooth morphism of relative dimension `r`
to a locally Noetherian base, then the fibre-component coefficient function is
locally constant. -/

/- Under smoothness of relative dimension `r`, the support of a relative
`r`-cycle is the function support of its fibre-component coefficient. -/

end AlgebraicGeometry.RelativeCycle
