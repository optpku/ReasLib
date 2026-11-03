/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.ProjectiveLineFamily

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

/- Lemma 42.21.1 (1): the zero endpoint fiber of an integral projective-line family of
`delta`-dimension `k + 1` that is contained in neither endpoint is an effective Cartier
divisor. -/

/- Lemma 42.21.1 (2): the infinity endpoint fiber of an integral projective-line family of
`delta`-dimension `k + 1` that is contained in neither endpoint is an effective Cartier
divisor. -/

/- Lemma 42.21.1 (3): the degree-`k` cycles of the zero and infinity fibers, viewed as
closed subschemes of `X`, are rationally equivalent. -/

/- Lemma 42.21.1 (4): the locally finite sum of the zero endpoint cycles minus the infinity
endpoint cycles of a family as above is rationally equivalent to zero. -/

/- Lemma 42.21.1 (5): every degree-`k` cycle rationally equivalent to zero is the locally
finite boundary of a family of integral closed subschemes of `X ×ₛ ℙ¹ₛ` of
`delta`-dimension `k + 1`, none contained in an endpoint fiber. -/

end AlgebraicGeometry
