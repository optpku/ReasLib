/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Differentials
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 53.8.4 (1): for a smooth proper one-dimensional scheme over a field with
bijective global-sections map, the finrank of global relative differentials is the genus. -/

/- Lemma 53.8.4 (2): under the same hypotheses, the curve degree of the rank-one
relative differential module is `2 * (genus X h_dimension hΓ : ℤ) - 2`. -/

end AlgebraicGeometry.SchemeOverField
