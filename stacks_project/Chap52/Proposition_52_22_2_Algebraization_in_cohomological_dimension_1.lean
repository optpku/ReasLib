/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Algebraization.CohomologicalDimensionOne
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry
open scoped ENat

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalModules

/- Proposition 52.22.2 (Algebraization in cohomological dimension 1) (1): in
Situation 52.16.1, a coherent formal module satisfying the `(2, 3)`-inequalities
extends to `S.X` when `A` has a dualizing complex and
`Ideal.LocalCohomology.dimension S.I S.I.fg_of_isNoetherianRing = 1`. -/

/- Proposition 52.22.2 (Algebraization in cohomological dimension 1) (2): if
`A` is `S.I`-adically complete under the hypotheses of (1), then the coherent
formal module is the completion of a coherent `𝒪_{S.U}`-module. -/

end AlgebraicGeometry.Scheme.CoherentFormalModules
