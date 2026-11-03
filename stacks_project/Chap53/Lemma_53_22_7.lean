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

/- Lemma 53.22.7: for a proper, reduced, connected, one-dimensional scheme `X` over
a field `k`, an invertible module `L` is globally generated when every reduced,
connected, one-dimensional closed subscheme `Y` satisfies the bound given by
`Scheme.Hom.cohomologyFinrank (Y.subschemeι ≫ X.hom)` on its structure sheaf
and `Scheme.Modules.curveDegreeOfInvertible` on the pullback of `L`. -/

end AlgebraicGeometry.SchemeOverField
