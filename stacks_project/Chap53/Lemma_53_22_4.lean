/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.GlobalGeneration

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 53.22.4 (1): for an integral proper curve with constant global functions,
an invertible module whose degree is at least `2 * genus X - 1 + deg Z` is globally generated,
where `Z` is a nonempty zero-dimensional closed subscheme. -/

/- Lemma 53.22.4 (2): under the same hypotheses, global sections of the invertible module
restrict surjectively along the inclusion of the nonempty zero-dimensional closed subscheme `Z`. -/

end AlgebraicGeometry.SchemeOverField
