/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Cohomology.DegreeBound
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme
open Scheme.DerivedQCoh.ProperDualizingComplex
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

/- Lemma 53.22.1 (1): let `X` be an integral proper curve over `k` whose global
functions are `k`, let `L` be an invertible module on `X`, and let `Z` be a
closed subscheme of dimension at most zero, possibly empty, with ideal module
`Z.toModule`. If
`H¹(X, Z.toModule ⊗ L)` is nonzero, then
`deg L ≤ 2 * genus X h_dimension hΓ - 2 + deg Z`, where `deg Z` is the
`k`-dimension of its global sections. -/

/- Lemma 53.22.1 (2): under the hypotheses of Lemma 53.22.1 (1), allowing the
closed subscheme `Z` to be empty, the degree bound is strict when the
ideal-tensor module `Z.toModule ⊗ L` is not
isomorphic to the curve dualizing module `curveDualizingModule X.hom`. -/

end AlgebraicGeometry.SchemeOverField
