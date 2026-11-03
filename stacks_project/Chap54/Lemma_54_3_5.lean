/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ResidualIdealLength

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
  AlgebraicGeometry.RingedSpace.IdealSheaf.Quotient
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.IsBlowup

/- Lemma 54.3.5 (1): if `d` is the largest exponent for which the extension of `I`
to the maximal-ideal blowup is contained in the `d`-th power of the exceptional ideal,
then `d` is positive. -/

/- Lemma 54.3.5 (2): if the residual ideal `I' = I𝒪_X(dE)` is represented by
`I𝒪_X = 𝒪_X(-dE) * I'`, then `𝒪_X / I'` is supported at finitely many closed points. -/

/- Lemma 54.3.5 (3): for the residual factor `I' = I𝒪_X(dE)`, the `A`-module length
of `A ⧸ I` is strictly larger than the length of `Γ(X, 𝒪_X / I')`. -/

/- Lemma 54.3.5 (4): for any enumeration of the closed support points of
`𝒪_X / I'`, its global `A`-module length bounds below the sum of its stalk lengths. -/

end AlgebraicGeometry.IsBlowup
